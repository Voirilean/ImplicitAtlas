import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement

/-!
# Basic facts about open Čech cohomology (Pardon A.4.1–A.4.5 and the refinement of A.4.11)

* A.4.1: the differential preserves alternating cochains and squares to zero.
* A.4.2: on the empty space the empty cover is final, so Čech cohomology vanishes.
* A.4.4: on a compact space finite covers suffice.
* A.4.5: on a compact space cohomology with compact supports agrees with cohomology.
* On a compact Hausdorff space every open cover is refined by a finite compact cover.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped DirectSum Classical

noncomputable section


namespace ImplicitAtlas.Full.XP.CechOpenBasics

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-! ## Faces and permutations -/

theorem succAbove_val {n : ℕ} (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def] <;> omega

theorem face_perm {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    ∃ τ : Equiv.Perm (Fin n), (σ ∘ i.succAbove = (σ i).succAbove ∘ τ) ∧
      Equiv.Perm.sign τ = (-1) ^ (i : ℕ) * (-1) ^ (σ i : ℕ) * Equiv.Perm.sign σ := by
  obtain ⟨P, hP⟩ : ∃ P : Equiv.Perm (Fin (n+1)),
      P = (σ i).cycleRange * σ * (i.cycleRange)⁻¹ := ⟨_, rfl⟩
  have hP0 : P 0 = 0 := by
    have h : (i.cycleRange)⁻¹ 0 = i := by
      rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_self]
    rw [hP, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, Fin.cycleRange_self]
  obtain ⟨⟨p, τ⟩, h⟩ : ∃ q, Equiv.Perm.decomposeFin.symm q = P :=
    ⟨Equiv.Perm.decomposeFin P, Equiv.symm_apply_apply _ _⟩
  have hp : p = 0 := by
    have := Equiv.Perm.decomposeFin_symm_apply_zero p τ
    rw [h, hP0] at this
    exact this.symm
  subst hp
  refine ⟨τ, ?_, ?_⟩
  · funext x
    have h1 : P x.succ = (τ x).succ := by
      rw [← h, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]
      rfl
    have h2 : (i.cycleRange)⁻¹ x.succ = i.succAbove x := by
      rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_succAbove]
    apply (σ i).cycleRange.injective
    simp only [Function.comp_apply]
    rw [Fin.cycleRange_succAbove, ← h1, hP, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2]
  · have h1 : Equiv.Perm.sign P = Equiv.Perm.sign τ := by
      rw [← h, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
    rw [← h1, hP, map_mul, map_mul, map_inv, Fin.sign_cycleRange, Fin.sign_cycleRange,
      Int.units_inv_eq_self]
    apply Units.ext
    push_cast
    ring

/-- The double alternating face sum vanishes. -/
theorem alt_sum_zero {p : ℕ} {M : Type} [AddCommGroup M] (g : (Fin (p+1) → Fin (p+3)) → M) :
    ∑ q : Fin (p+3) × Fin (p+2),
      ((-1 : ℤ) ^ (q.1 : ℕ) * (-1) ^ (q.2 : ℕ)) • g (q.1.succAbove ∘ q.2.succAbove) = 0 := by
  let φ : Fin (p+3) × Fin (p+2) → Fin (p+3) × Fin (p+2) := fun q =>
    if h : (q.2 : ℕ) < q.1 then
      (⟨q.2, by have := q.2.isLt; omega⟩, ⟨(q.1 : ℕ) - 1, by have := q.1.isLt; omega⟩)
    else (⟨(q.2 : ℕ) + 1, by have := q.2.isLt; omega⟩,
      ⟨q.1, by have := q.2.isLt; omega⟩)
  have hpos : ∀ q : Fin (p+3) × Fin (p+2), (q.2 : ℕ) < q.1 →
      ((φ q).1 : ℕ) = q.2 ∧ ((φ q).2 : ℕ) = q.1 - 1 := by
    intro q h
    simp only [φ, dif_pos h, and_self]
  have hneg : ∀ q : Fin (p+3) × Fin (p+2), ¬ (q.2 : ℕ) < q.1 →
      ((φ q).1 : ℕ) = q.2 + 1 ∧ ((φ q).2 : ℕ) = q.1 := by
    intro q h
    simp only [φ, dif_neg h, and_self]
  refine Finset.sum_involution (fun q _ => φ q) (fun q _ => ?_) (fun q _ _ => ?_)
    (fun _ _ => Finset.mem_univ _) (fun q _ => ?_)
  · have hg : g ((φ q).1.succAbove ∘ (φ q).2.succAbove) = g (q.1.succAbove ∘ q.2.succAbove) := by
      refine congrArg g (funext fun x => Fin.ext ?_)
      simp only [Function.comp_apply, succAbove_val]
      by_cases h : (q.2 : ℕ) < q.1
      · rw [(hpos q h).1, (hpos q h).2]
        split_ifs <;> omega
      · rw [(hneg q h).1, (hneg q h).2]
        split_ifs <;> omega
    have hs : (-1 : ℤ) ^ (q.1 : ℕ) * (-1) ^ (q.2 : ℕ) +
        (-1) ^ ((φ q).1 : ℕ) * (-1) ^ ((φ q).2 : ℕ) = 0 := by
      by_cases h : (q.2 : ℕ) < q.1
      · obtain ⟨k, hk⟩ : ∃ k, (q.1 : ℕ) = k + 1 := ⟨q.1 - 1, by omega⟩
        rw [(hpos q h).1, (hpos q h).2, hk, Nat.add_sub_cancel]
        ring
      · rw [(hneg q h).1, (hneg q h).2]
        ring
    rw [hg, ← add_smul, hs, zero_smul]
  · intro e
    replace e : φ q = q := e
    have h1 : ((φ q).1 : ℕ) = q.1 := by rw [e]
    by_cases h : (q.2 : ℕ) < q.1
    · rw [(hpos q h).1] at h1
      omega
    · rw [(hneg q h).1] at h1
      omega
  · show φ (φ q) = q
    by_cases h : (q.2 : ℕ) < q.1
    · have h' : ¬ ((φ q).2 : ℕ) < (φ q).1 := by
        rw [(hpos q h).1, (hpos q h).2]; omega
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [(hneg _ h').1, (hpos q h).2]; omega
      · rw [(hneg _ h').2, (hpos q h).1]
    · have h' : ((φ q).2 : ℕ) < (φ q).1 := by
        rw [(hneg q h).1, (hneg q h).2]; omega
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · rw [(hpos _ h').1, (hneg q h).2]
      · rw [(hpos _ h').2, (hneg q h).1]; omega

/-! ## The alternating Čech complex -/

section Complex

variable (F : OpenModule R X) (V : OpenCechCover X)

/-- The cochain `c` at the tuple `t ∘ f`, restricted to the patch of `t`. -/
def pull {p m : ℕ} (c : CechCochains F V p) (t : Fin m → V.ι) (f : Fin (p+1) → Fin m) :
    F.obj (cechPatch V t) :=
  (F.res (cechPatch V (t ∘ f)) (cechPatch V t) (cechPatch_le_comp V t f)).hom (c (t ∘ f))

theorem cechD_apply {p : ℕ} (c : CechCochains F V p) (t : Fin (p+2) → V.ι) :
    HA.cechD F V p c t = ∑ i : Fin (p+2), ((-1 : ℤ) ^ (i : ℕ)) • pull F V c t i.succAbove := rfl

theorem pull_congr {p m : ℕ} (c : CechCochains F V p) (t : Fin m → V.ι)
    {f f' : Fin (p+1) → Fin m} (e : t ∘ f = t ∘ f') : pull F V c t f = pull F V c t f' := by
  have key : ∀ (u u' : Fin (p+1) → V.ι) (_ : u = u') (h : cechPatch V t ≤ cechPatch V u)
      (h' : cechPatch V t ≤ cechPatch V u'),
      (F.res _ _ h).hom (c u) = (F.res _ _ h').hom (c u') := by
    intro u u' e h h'
    subst e
    rfl
  exact key _ _ e _ _

theorem pull_perm {p m : ℕ} {c : CechCochains F V p} (hc : c ∈ cechAlt F V p)
    (t : Fin m → V.ι) (f : Fin (p+1) → Fin m) (τ : Equiv.Perm (Fin (p+1))) :
    pull F V c t (f ∘ τ) = ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • pull F V c t f := by
  have h1 := F.res_res_apply (cechPatch_le_comp V (t ∘ f) τ) (cechPatch_le_comp V t f)
    (c ((t ∘ f) ∘ τ))
  refine h1.symm.trans ?_
  refine (congrArg (fun y => (F.res _ _ (cechPatch_le_comp V t f)).hom y)
    (hc.2 τ (t ∘ f))).trans ?_
  exact map_zsmul (F.res _ _ (cechPatch_le_comp V t f)).hom _ _

theorem res_cechD {p m : ℕ} (c : CechCochains F V p) (t : Fin m → V.ι)
    (a : Fin (p+2) → Fin m) :
    pull F V (HA.cechD F V p c) t a =
      ∑ b : Fin (p+2), ((-1 : ℤ) ^ (b : ℕ)) • pull F V c t (a ∘ b.succAbove) := by
  change (F.res _ _ (cechPatch_le_comp V t a)).hom
    (∑ b : Fin (p+2), ((-1 : ℤ) ^ (b : ℕ)) • pull F V c (t ∘ a) b.succAbove) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul]
  congr 1
  exact F.res_res_apply (cechPatch_le_comp V (t ∘ a) b.succAbove) (cechPatch_le_comp V t a) _

theorem cechD_cechD (p : ℕ) (c : CechCochains F V p) :
    HA.cechD F V (p+1) (HA.cechD F V p c) = 0 := by
  funext t
  rw [cechD_apply]
  simp only [res_cechD, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  exact alt_sum_zero (fun f => pull F V c t f)

theorem cechD_alt {p : ℕ} {c : CechCochains F V p} (hc : c ∈ cechAlt F V p) :
    HA.cechD F V p c ∈ cechAlt F V (p+1) := by
  refine ⟨fun t ht => ?_, fun σ t => ?_⟩
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, t i = t j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at ht
      obtain ⟨i, j, h, hne⟩ := ht
      exact ⟨i, j, h, hne⟩
    rw [cechD_apply]
    have hother : ∀ k : Fin (p+2), k ≠ i ∧ k ≠ j →
        ((-1 : ℤ) ^ (k : ℕ)) • pull F V c t k.succAbove = 0 := by
      intro k hk
      obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hk.1.symm
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hk.2.symm
      have hni : ¬ Function.Injective (t ∘ k.succAbove) := by
        intro hinj
        have : x = y := hinj (by simp only [Function.comp_apply, hx, hy, hij])
        exact hne (by rw [← hx, ← hy, this])
      have h0 : pull F V c t k.succAbove = 0 := by
        unfold pull
        rw [hc.1 _ hni, map_zero]
      rw [h0, smul_zero]
    rw [Fintype.sum_eq_add i j hne hother]
    obtain ⟨ρ, hρ, hsign⟩ := face_perm (Equiv.swap i j) j
    rw [Equiv.swap_apply_right] at hρ hsign
    have ht' : t ∘ Equiv.swap i j = t := by
      funext x
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hij]
      · rw [h2, hij]
      · rfl
    have hj : pull F V c t j.succAbove = ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) •
        pull F V c t i.succAbove := by
      rw [← pull_perm F V hc t i.succAbove ρ]
      refine pull_congr F V c t ?_
      rw [← hρ, ← Function.comp_assoc, ht']
    rw [hj, smul_smul, ← add_smul]
    have h0 : (-1 : ℤ) ^ (i : ℕ) + (-1) ^ (j : ℕ) * ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) = 0 := by
      have hsq : (-1 : ℤ) ^ (j : ℕ) * (-1) ^ (j : ℕ) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsign, Equiv.Perm.sign_swap hne]
      push_cast
      linear_combination (-(-1 : ℤ) ^ (i : ℕ)) * hsq
    rw [h0, zero_smul]
  · have h1 : (F.res (cechPatch V (t ∘ σ)) (cechPatch V t) (cechPatch_le_comp V t σ)).hom
        (HA.cechD F V p c (t ∘ σ)) = pull F V (HA.cechD F V p c) t σ := rfl
    rw [h1, res_cechD, cechD_apply, Finset.smul_sum]
    rw [← Equiv.sum_comp σ (fun k : Fin (p+2) => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
      (((-1 : ℤ) ^ (k : ℕ)) • pull F V c t k.succAbove))]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨ρ, hρ, hsign⟩ := face_perm σ k
    have hk : pull F V c t (σ ∘ k.succAbove) = ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) •
        pull F V c t (σ k).succAbove := by
      rw [← pull_perm F V hc t (σ k).succAbove ρ, hρ]
    rw [hk, smul_smul, smul_smul]
    congr 1
    have hsq : (-1 : ℤ) ^ (k : ℕ) * (-1) ^ (k : ℕ) = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsign]
    push_cast
    linear_combination ((-1 : ℤ) ^ (σ k : ℕ) * ((Equiv.Perm.sign σ : ℤˣ) : ℤ)) * hsq

theorem cechComplex : CechComplexStatement F := fun V p =>
  ⟨fun _ hc => cechD_alt F V hc, fun c => cechD_cechD F V p c⟩

end Complex

/-! ## Functoriality of cocycles, coboundaries and relations -/

theorem map_cocycle {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (f : CoverRefinement V W) {p : ℕ} {z : CechCochains F V p} (hz : z ∈ cechCocycles F V p) :
    cechMap u f p z ∈ cechCocycles G W p := by
  have h := SheafImages.finiteFiber_cechMap u f p
  refine ⟨h.1 z hz.1, ?_⟩
  have hd : HA.cechD F V p z = 0 := hz.2
  show HA.cechD G W p (cechMap u f p z) = 0
  rw [h.2 z, hd, map_zero]

theorem map_coboundary {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (f : CoverRefinement V W) (p : ℕ) {b : CechCochains F V p}
    (hb : b ∈ cechCoboundaries F V p) : cechMap u f p b ∈ cechCoboundaries G W p := by
  cases p with
  | zero =>
    have h0 : b = 0 := (Submodule.mem_bot R).mp hb
    rw [h0, map_zero]
    exact zero_mem _
  | succ p =>
    obtain ⟨a, ha, rfl⟩ := hb
    have h := SheafImages.finiteFiber_cechMap u f p
    exact ⟨cechMap u f p a, h.1 a ha, h.2 a⟩

section Colim

variable (F : OpenModule R X) (p : ℕ)

/-- The summand inclusion of the direct limit. -/
abbrev incl (V : OpenCechCover X) : CechCochains F V p →ₗ[R] CechAmbient F p :=
  DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V

theorem mem_Z {𝒞 : Set (OpenCechCover X)} {V : OpenCechCover X} (hV : V ∈ 𝒞)
    {z : CechCochains F V p} (hz : z ∈ cechCocycles F V p) : incl F p V z ∈ cechZ 𝒞 F p :=
  Submodule.mem_iSup_of_mem V (Submodule.mem_iSup_of_mem hV ⟨z, hz, rfl⟩)

theorem mem_rel_bd {𝒞 : Set (OpenCechCover X)} {V : OpenCechCover X} (hV : V ∈ 𝒞)
    {b : CechCochains F V p} (hb : b ∈ cechCoboundaries F V p) :
    incl F p V b ∈ cechRel 𝒞 F p :=
  Submodule.mem_sup_left (Submodule.mem_iSup_of_mem V (Submodule.mem_iSup_of_mem hV ⟨b, hb, rfl⟩))

theorem mem_rel_refine {𝒞 : Set (OpenCechCover X)} {V W : OpenCechCover X} (hV : V ∈ 𝒞)
    (hW : W ∈ 𝒞) (f : CoverRefinement V W) {z : CechCochains F V p}
    (hz : z ∈ cechCocycles F V p) :
    incl F p W (cechMap (𝟙 F.diagram) f p z) - incl F p V z ∈ cechRel 𝒞 F p :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨V, W, hV, hW, f, z, hz, rfl⟩)

theorem cechZ_le {𝒞 : Set (OpenCechCover X)} (M : Submodule R (CechAmbient F p))
    (h : ∀ V ∈ 𝒞, ∀ z ∈ cechCocycles F V p, incl F p V z ∈ M) : cechZ 𝒞 F p ≤ M := by
  refine iSup₂_le fun V hV => ?_
  rintro y ⟨z, hz, rfl⟩
  exact h V hV z hz

theorem cechRel_le {𝒞 : Set (OpenCechCover X)} (M : Submodule R (CechAmbient F p))
    (hb : ∀ V ∈ 𝒞, ∀ b ∈ cechCoboundaries F V p, incl F p V b ∈ M)
    (hr : ∀ V ∈ 𝒞, ∀ W ∈ 𝒞, ∀ (f : CoverRefinement V W), ∀ z ∈ cechCocycles F V p,
      incl F p W (cechMap (𝟙 F.diagram) f p z) - incl F p V z ∈ M) : cechRel 𝒞 F p ≤ M := by
  refine sup_le (iSup₂_le fun V hV => ?_) (Submodule.span_le.mpr ?_)
  · rintro y ⟨b, hb', rfl⟩
    exact hb V hV b hb'
  · rintro y ⟨V, W, hV, hW, f, z, hz, rfl⟩
    exact hr V hV W hW f z hz

/-! ### The empty space -/

theorem emptySpace (R X : Type) [CommRing R] [TopologicalSpace X] [IsEmpty X] :
    EmptySpaceStatement R X := by
  intro F p
  have hle : cechZ Set.univ F p ≤ cechRel Set.univ F p := by
    refine cechZ_le F p _ fun V _ z hz => ?_
    let f : CoverRefinement V (emptyCover X) := ⟨fun e => Empty.elim e, fun e => Empty.elim e⟩
    have h := mem_rel_refine F p (𝒞 := Set.univ) (Set.mem_univ V) (Set.mem_univ (emptyCover X))
      f hz
    have h0 : cechMap (𝟙 F.diagram) f p z = 0 := funext fun t => Empty.elim (t 0)
    rw [h0, map_zero, zero_sub, neg_mem_iff] at h
    exact h
  have h0 : ∀ x : openCechH F p, x = 0 := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hle z.2)
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩

/-! ### Finite covers -/

theorem exists_finite [CompactSpace X] (V : OpenCechCover X) :
    ∃ W : OpenCechCover X, Nonempty (CoverRefinement V W) ∧ Finite W.ι := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun a => (V.set a : Set X))
    (fun a => (V.set a).2) (fun x _ => by
      obtain ⟨a, ha⟩ := V.covers x
      exact Set.mem_iUnion.mpr ⟨a, ha⟩)
  refine ⟨⟨s, fun a => V.set a.1, fun x => ?_⟩, ⟨⟨Subtype.val, fun _ => le_rfl⟩⟩,
    inferInstanceAs (Finite s)⟩
  obtain ⟨a, ha, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨⟨a, ha⟩, hx⟩

/-- A chosen finite refinement, the identity on finite covers. -/
def fin [CompactSpace X] (V : OpenCechCover X) :
    {q : Σ W : OpenCechCover X, CoverRefinement V W // Finite q.1.ι} :=
  if h : Finite V.ι then ⟨⟨V, CoverRefinement.refl V⟩, h⟩
  else ⟨⟨(exists_finite V).choose, (exists_finite V).choose_spec.1.some⟩,
    (exists_finite V).choose_spec.2⟩

theorem cechMap_comp {V₁ V₂ V₃ : OpenCechCover X} (f : CoverRefinement V₁ V₂)
    (g : CoverRefinement V₂ V₃) (c : CechCochains F V₁ p) :
    cechMap (𝟙 F.diagram) g p (cechMap (𝟙 F.diagram) f p c) =
      cechMap (𝟙 F.diagram) (⟨f.toFun ∘ g.toFun, fun w => (g.le w).trans (f.le _)⟩ :
        CoverRefinement V₁ V₃) p c := by
  funext t
  exact F.res_res_apply (cechPatch_refine f (g.toFun ∘ t)) (cechPatch_refine g t) _

/-- The common product refinement of two covers. -/
def prodCover (V W : OpenCechCover X) : OpenCechCover X :=
  ⟨V.ι × W.ι, fun ab => V.set ab.1 ⊓ W.set ab.2, fun x => by
    obtain ⟨a, ha⟩ := V.covers x
    obtain ⟨b, hb⟩ := W.covers x
    exact ⟨(a, b), ha, hb⟩⟩

def prodFst (V W : OpenCechCover X) : CoverRefinement V (prodCover V W) :=
  ⟨Prod.fst, fun _ => inf_le_left⟩

def prodSnd (V W : OpenCechCover X) : CoverRefinement W (prodCover V W) :=
  ⟨Prod.snd, fun _ => inf_le_right⟩

/-- The retraction of the ambient module onto finite covers. -/
def rho [CompactSpace X] : CechAmbient F p →ₗ[R] CechAmbient F p :=
  DirectSum.toModule R (OpenCechCover X) (CechAmbient F p) fun V =>
    incl F p (fin V).1.1 ∘ₗ cechMap (𝟙 F.diagram) (fin V).1.2 p

theorem rho_incl [CompactSpace X] (V : OpenCechCover X) (c : CechCochains F V p) :
    rho F p (incl F p V c) = incl F p (fin V).1.1 (cechMap (𝟙 F.diagram) (fin V).1.2 p c) :=
  DirectSum.toModule_lof (R := R) (M := fun V => CechCochains F V p)
    (N := CechAmbient F p) V c

theorem fin_of_finite [CompactSpace X] (V : OpenCechCover X) (hV : Finite V.ι) :
    fin V = ⟨⟨V, CoverRefinement.refl V⟩, hV⟩ := dif_pos hV

theorem rho_fix [CompactSpace X] (V : OpenCechCover X) (hV : Finite V.ι)
    (c : CechCochains F V p) : rho F p (incl F p V c) = incl F p V c := by
  rw [rho_incl, fin_of_finite V hV]
  exact congrArg (incl F p V) (cechMap_id_refl F V p c)

theorem rho_Z [CompactSpace X] (x : CechAmbient F p)
    (hx : x ∈ cechZ {V : OpenCechCover X | Finite V.ι} F p) : rho F p x = x := by
  have h : cechZ {V : OpenCechCover X | Finite V.ι} F p ≤
      LinearMap.eqLocus (rho F p) LinearMap.id :=
    cechZ_le F p _ fun V hV z _ => rho_fix F p V hV z
  exact h hx

theorem prod_rel {V W A B : OpenCechCover X} [Finite A.ι] [Finite B.ι]
    (α : CoverRefinement V A) (β : CoverRefinement W B) (g : CoverRefinement V W)
    {z : CechCochains F V p} (hz : z ∈ cechCocycles F V p) :
    incl F p B (cechMap (𝟙 F.diagram) β p (cechMap (𝟙 F.diagram) g p z)) -
      incl F p A (cechMap (𝟙 F.diagram) α p z) ∈
      cechRel {V : OpenCechCover X | Finite V.ι} F p := by
  have hU : Finite (prodCover A B).ι := inferInstanceAs (Finite (A.ι × B.ι))
  have c1 : cechMap (𝟙 F.diagram) α p z ∈ cechCocycles F A p := map_cocycle _ _ hz
  have c2 : cechMap (𝟙 F.diagram) β p (cechMap (𝟙 F.diagram) g p z) ∈ cechCocycles F B p :=
    map_cocycle _ _ (map_cocycle _ _ hz)
  have r1 := mem_rel_refine F p (𝒞 := {V : OpenCechCover X | Finite V.ι})
    (V := A) (W := prodCover A B) ‹Finite A.ι› hU (prodFst A B) c1
  have r2 := mem_rel_refine F p (𝒞 := {V : OpenCechCover X | Finite V.ι})
    (V := B) (W := prodCover A B) ‹Finite B.ι› hU (prodSnd A B) c2
  have r3 : incl F p (prodCover A B)
      (cechMap (𝟙 F.diagram) (prodSnd A B) p
          (cechMap (𝟙 F.diagram) β p (cechMap (𝟙 F.diagram) g p z)) -
        cechMap (𝟙 F.diagram) (prodFst A B) p (cechMap (𝟙 F.diagram) α p z)) ∈
      cechRel {V : OpenCechCover X | Finite V.ι} F p := by
    refine mem_rel_bd F p (𝒞 := {V : OpenCechCover X | Finite V.ι}) (V := prodCover A B) hU ?_
    rw [cechMap_comp, cechMap_comp, cechMap_comp]
    exact SheafImages.finiteFiber_refinement_independence F V (prodCover A B) _ _ p z hz
  rw [map_sub] at r3
  have h := add_mem (sub_mem r1 r2) r3
  refine (congrArg (· ∈ cechRel {V : OpenCechCover X | Finite V.ι} F p) ?_).mp h
  abel

theorem rho_rel [CompactSpace X] (x : CechAmbient F p) (hx : x ∈ cechRel Set.univ F p) :
    rho F p x ∈ cechRel {V : OpenCechCover X | Finite V.ι} F p := by
  have h : cechRel Set.univ F p ≤
      Submodule.comap (rho F p) (cechRel {V : OpenCechCover X | Finite V.ι} F p) := by
    refine cechRel_le F p _ (fun V _ b hb => ?_) (fun V _ W _ g z hz => ?_)
    · rw [Submodule.mem_comap, rho_incl]
      exact mem_rel_bd F p (fin V).2 (map_coboundary _ _ p hb)
    · rw [Submodule.mem_comap, map_sub, rho_incl, rho_incl]
      have : Finite (fin V).1.1.ι := (fin V).2
      have : Finite (fin W).1.1.ι := (fin W).2
      exact prod_rel F p (fin V).1.2 (fin W).1.2 g hz
  exact h hx

theorem cechZ_sup [CompactSpace X] :
    cechZ Set.univ F p ≤ cechZ {V : OpenCechCover X | Finite V.ι} F p ⊔ cechRel Set.univ F p := by
  refine cechZ_le F p _ fun V _ z hz => ?_
  have h1 : incl F p (fin V).1.1 (cechMap (𝟙 F.diagram) (fin V).1.2 p z) ∈
      cechZ {V : OpenCechCover X | Finite V.ι} F p :=
    mem_Z F p (fin V).2 (map_cocycle _ _ hz)
  have h2 := mem_rel_refine F p (𝒞 := Set.univ) (V := V) (W := (fin V).1.1) (Set.mem_univ _)
    (Set.mem_univ _) (fin V).1.2 hz
  refine Submodule.mem_sup.mpr ⟨_, h1, _, neg_mem h2, ?_⟩
  abel

theorem finiteCovers [CompactSpace X] : FiniteCoversStatement F := by
  intro _ p
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk (⟨z.1, cechZ_mono (Set.subset_univ _) F p z.2⟩ :
      cechZ Set.univ F p) : openCechH F p) = 0 at hx
    have h1 := (Submodule.Quotient.mk_eq_zero _).mp hx
    change z.1 ∈ cechRel Set.univ F p at h1
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change z.1 ∈ cechRel {V : OpenCechCover X | Finite V.ι} F p
    have h2 := rho_rel F p z.1 h1
    rw [rho_Z F p z.1 z.2] at h2
    exact h2
  · intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (cechZ_sup F p z.2)
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
    refine (Submodule.Quotient.eq _).mpr ?_
    have e : a - z.1 = -b := by rw [← hab]; abel
    have h : a - z.1 ∈ cechRel Set.univ F p := e ▸ neg_mem hb
    exact h

end Colim

/-! ### Compact supports -/

section Supports

variable [T2Space X] (F : OpenModule R X)

/-- The whole space, as a compact set. -/
def univK (X : Type) [TopologicalSpace X] [CompactSpace X] : KSet X :=
  ⟨Set.univ, isCompact_univ⟩

theorem supp_univ [CompactSpace X] (hF : OpenSheafCondition F) (U : Opens X) (x : F.obj U) :
    x ∈ supportedSections F U (univK X) := by
  have hempty : ∀ W : Opens X, W = ⨆ a : Empty, (Empty.elim a : Opens X) →
      Subsingleton (F.obj W) := by
    intro W hW
    subst hW
    obtain ⟨t, _, ht⟩ := hF Empty (fun e => Empty.elim e) (fun e => Empty.elim e)
      (fun e => Empty.elim e)
    exact ⟨fun x y => (ht x (fun a => Empty.elim a)).trans (ht y (fun a => Empty.elim a)).symm⟩
  have : Subsingleton (F.obj (removeCompact U (univK X))) := by
    refine hempty _ ?_
    rw [iSup_of_empty]
    exact Opens.ext (Set.diff_univ (s := (U : Set X)))
  exact LinearMap.mem_ker.mpr (Subsingleton.elim _ _)

/-- On a compact space with a sheaf, every section is supported on the whole space. -/
def lift [CompactSpace X] (hF : OpenSheafCondition F) : F.Hom (supportedModule F (univK X)) where
  app U := ModuleCat.ofHom
    (LinearMap.codRestrict (supportedSections F U.unop (univK X)) LinearMap.id
      (supp_univ F hF U.unop))
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext rfl

theorem incl_lift [CompactSpace X] (hF : OpenSheafCondition F) (V : OpenCechCover X) (p : ℕ)
    (y : CechCochains F V p) :
    cechMap (supportedInclusion F (univK X)) (CoverRefinement.refl V) p
      (cechMap (lift F hF) (CoverRefinement.refl V) p y) = y := by
  funext t
  exact (F.res_self_apply _ _).trans (F.res_self_apply _ _)

theorem lift_incl [CompactSpace X] (hF : OpenSheafCondition F) (K : KSet X) (h : K ≤ univK X)
    (V : OpenCechCover X) (p : ℕ) (c : CechCochains (supportedModule F K) V p) :
    cechMap (lift F hF) (CoverRefinement.refl V) p
      (cechMap (supportedInclusion F K) (CoverRefinement.refl V) p c) =
    cechMap (supportedMono F h) (CoverRefinement.refl V) p c := by
  funext t
  apply Subtype.ext
  exact F.res_self_apply _ _

theorem incl_refine (K : KSet X) {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ)
    (z : CechCochains (supportedModule F K) V p) :
    cechMap (supportedInclusion F K) (CoverRefinement.refl W) p
      (cechMap (𝟙 (supportedModule F K).diagram) f p z) =
    cechMap (𝟙 F.diagram) f p
      (cechMap (supportedInclusion F K) (CoverRefinement.refl V) p z) := by
  funext t
  refine (F.res_self_apply _ _).trans ?_
  exact (congrArg (fun y => (F.res _ _ (cechPatch_refine f t)).hom y)
    (F.res_self_apply _ (z (f.toFun ∘ t)).1)).symm

theorem lift_refine [CompactSpace X] (hF : OpenSheafCondition F) {V W : OpenCechCover X}
    (f : CoverRefinement V W) (p : ℕ) (z : CechCochains F V p) :
    cechMap (lift F hF) (CoverRefinement.refl W) p (cechMap (𝟙 F.diagram) f p z) =
    cechMap (𝟙 (supportedModule F (univK X)).diagram) f p
      (cechMap (lift F hF) (CoverRefinement.refl V) p z) := by
  funext t
  apply Subtype.ext
  refine (F.res_self_apply _ _).trans ?_
  exact (congrArg (fun y => (F.res _ _ (cechPatch_refine f t)).hom y)
    (F.res_self_apply _ (z (f.toFun ∘ t)))).symm

theorem incl_mono (K L : KSet X) (h : K ≤ L) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) :
    cechMap (supportedInclusion F L) (CoverRefinement.refl V) p
      (cechMap (supportedMono F h) (CoverRefinement.refl V) p c) =
    cechMap (supportedInclusion F K) (CoverRefinement.refl V) p c := by
  funext t
  change (F.res (cechPatch V t) (cechPatch V t) le_rfl).hom
      ((F.res (cechPatch V t) (cechPatch V t) le_rfl).hom (c t).1) =
    (F.res (cechPatch V t) (cechPatch V t) le_rfl).hom (c t).1
  exact F.res_self_apply _ _

/-- The summand inclusion of the compactly supported direct limit. -/
def cincl (p : ℕ) (K : KSet X) (V : OpenCechCover X) :
    CechCochains (supportedModule F K) V p →ₗ[R] CompactCechAmbient F p :=
  DirectSum.lof R (KSet X × OpenCechCover X)
    (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (K, V)

theorem g_cincl (p : ℕ) (K : KSet X) (V : OpenCechCover X)
    (c : CechCochains (supportedModule F K) V p) :
    compactToOpenAmbient F p (cincl F p K V c) =
      incl F p V (cechMap (supportedInclusion F K) (CoverRefinement.refl V) p c) :=
  compactToOpenAmbient_lof F p K V c

theorem cincl_Z (p : ℕ) (K : KSet X) (V : OpenCechCover X)
    (c : CechCochains (supportedModule F K) V p)
    (hc : c ∈ cechCocycles (supportedModule F K) V p) : cincl F p K V c ∈ compactCechZ F p :=
  Submodule.mem_iSup_of_mem (K, V) ⟨c, hc, rfl⟩

theorem cincl_B (p : ℕ) (K : KSet X) (V : OpenCechCover X)
    (b : CechCochains (supportedModule F K) V p)
    (hb : b ∈ cechCoboundaries (supportedModule F K) V p) : cincl F p K V b ∈ compactCechRel F p :=
  Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (K, V) ⟨b, hb, rfl⟩)

theorem cincl_R (p : ℕ) (K : KSet X) (V W : OpenCechCover X) (f : CoverRefinement V W)
    (z : CechCochains (supportedModule F K) V p)
    (hz : z ∈ cechCocycles (supportedModule F K) V p) :
    cincl F p K W (cechMap (𝟙 (supportedModule F K).diagram) f p z) - cincl F p K V z ∈
      compactCechRel F p :=
  Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨K, V, W, f, z, hz, rfl⟩))

theorem cincl_M (p : ℕ) (K L : KSet X) (h : K ≤ L) (V : OpenCechCover X)
    (z : CechCochains (supportedModule F K) V p)
    (hz : z ∈ cechCocycles (supportedModule F K) V p) :
    cincl F p L V (cechMap (supportedMono F h) (CoverRefinement.refl V) p z) - cincl F p K V z ∈
      compactCechRel F p :=
  Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨K, L, h, V, z, hz, rfl⟩))

theorem compactZ_le (p : ℕ) (M : Submodule R (CompactCechAmbient F p))
    (h : ∀ (K : KSet X) (V : OpenCechCover X), ∀ z ∈ cechCocycles (supportedModule F K) V p,
      cincl F p K V z ∈ M) : compactCechZ F p ≤ M := by
  refine iSup_le fun KV => ?_
  rintro y ⟨c, hc, rfl⟩
  exact h KV.1 KV.2 c hc

theorem g_Z (p : ℕ) (x : CompactCechAmbient F p) (hx : x ∈ compactCechZ F p) :
    compactToOpenAmbient F p x ∈ cechZ Set.univ F p := by
  have h : compactCechZ F p ≤ Submodule.comap (compactToOpenAmbient F p) (cechZ Set.univ F p) := by
    refine compactZ_le F p _ fun K V c hc => ?_
    rw [Submodule.mem_comap, g_cincl]
    exact mem_Z F p (Set.mem_univ V) (map_cocycle _ _ hc)
  exact h hx

theorem g_B (p : ℕ) (x : CompactCechAmbient F p) (hx : x ∈ compactCechRel F p) :
    compactToOpenAmbient F p x ∈ cechRel Set.univ F p := by
  have h : compactCechRel F p ≤
      Submodule.comap (compactToOpenAmbient F p) (cechRel Set.univ F p) := by
    refine sup_le (iSup_le fun KV => ?_) (Submodule.span_le.mpr ?_)
    · rintro y ⟨b, hb, rfl⟩
      change compactToOpenAmbient F p (cincl F p KV.1 KV.2 b) ∈ cechRel Set.univ F p
      rw [g_cincl]
      exact mem_rel_bd F p (Set.mem_univ _) (map_coboundary _ _ p hb)
    · rintro y (⟨K, V, W, f, z, hz, rfl⟩ | ⟨K, L, h, V, z, hz, rfl⟩)
      · change compactToOpenAmbient F p
          (cincl F p K W (cechMap (𝟙 (supportedModule F K).diagram) f p z) - cincl F p K V z) ∈
            cechRel Set.univ F p
        rw [map_sub, g_cincl, g_cincl, incl_refine]
        exact mem_rel_refine F p (Set.mem_univ V) (Set.mem_univ W) f (map_cocycle _ _ hz)
      · change compactToOpenAmbient F p
          (cincl F p L V (cechMap (supportedMono F h) (CoverRefinement.refl V) p z) -
            cincl F p K V z) ∈ cechRel Set.univ F p
        rw [map_sub, g_cincl, g_cincl, incl_mono, sub_self]
        exact zero_mem _
  exact h hx

/-- The inverse of the comparison map on ambient modules. -/
def psi [CompactSpace X] (hF : OpenSheafCondition F) (p : ℕ) :
    CechAmbient F p →ₗ[R] CompactCechAmbient F p :=
  DirectSum.toModule R (OpenCechCover X) (CompactCechAmbient F p) fun V =>
    cincl F p (univK X) V ∘ₗ cechMap (lift F hF) (CoverRefinement.refl V) p

theorem psi_incl [CompactSpace X] (hF : OpenSheafCondition F) (p : ℕ) (V : OpenCechCover X)
    (c : CechCochains F V p) :
    psi F hF p (incl F p V c) =
      cincl F p (univK X) V (cechMap (lift F hF) (CoverRefinement.refl V) p c) :=
  DirectSum.toModule_lof (R := R) (M := fun V => CechCochains F V p)
    (N := CompactCechAmbient F p) V c

theorem psi_rel [CompactSpace X] (hF : OpenSheafCondition F) (p : ℕ) (x : CechAmbient F p)
    (hx : x ∈ cechRel Set.univ F p) : psi F hF p x ∈ compactCechRel F p := by
  have h : cechRel Set.univ F p ≤ Submodule.comap (psi F hF p) (compactCechRel F p) := by
    refine cechRel_le F p _ (fun V _ b hb => ?_) (fun V _ W _ f z hz => ?_)
    · rw [Submodule.mem_comap, psi_incl]
      exact cincl_B F p (univK X) V _ (map_coboundary _ _ p hb)
    · rw [Submodule.mem_comap, map_sub, psi_incl, psi_incl, lift_refine]
      exact cincl_R F p (univK X) V W f _ (map_cocycle _ _ hz)
  exact h hx

theorem psi_g [CompactSpace X] (hF : OpenSheafCondition F) (p : ℕ) (x : CompactCechAmbient F p)
    (hx : x ∈ compactCechZ F p) :
    psi F hF p (compactToOpenAmbient F p x) - x ∈ compactCechRel F p := by
  have h : compactCechZ F p ≤
      Submodule.comap (psi F hF p ∘ₗ compactToOpenAmbient F p - LinearMap.id)
        (compactCechRel F p) := by
    refine compactZ_le F p _ fun K V c hc => ?_
    have h : K ≤ univK X := Set.subset_univ K.1
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      g_cincl, psi_incl, lift_incl F hF K h]
    exact cincl_M F p K (univK X) h V c hc
  exact h hx

theorem g_sur [CompactSpace X] (hF : OpenSheafCondition F) (p : ℕ) (x : CechAmbient F p)
    (hx : x ∈ cechZ Set.univ F p) :
    ∃ w ∈ compactCechZ F p, compactToOpenAmbient F p w = x := by
  have h : cechZ Set.univ F p ≤ Submodule.map (compactToOpenAmbient F p) (compactCechZ F p) := by
    refine cechZ_le F p _ fun V _ z hz => ?_
    refine ⟨cincl F p (univK X) V (cechMap (lift F hF) (CoverRefinement.refl V) p z),
      cincl_Z F p (univK X) V _ (map_cocycle _ _ hz), ?_⟩
    rw [g_cincl, incl_lift]
  exact h hx

theorem compactSupports [CompactSpace X] : CompactSupportsStatement F := by
  intro hF p
  refine ⟨⟨fun z hz => g_Z F p z hz, fun b hb => g_B F p b hb⟩, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change (Submodule.Quotient.mk
      (⟨compactToOpenAmbient F p z.1, g_Z F p z.1 z.2⟩ : cechZ Set.univ F p) :
        openCechH F p) = 0 at hx
    have h1 := (Submodule.Quotient.mk_eq_zero _).mp hx
    change compactToOpenAmbient F p z.1 ∈ cechRel Set.univ F p at h1
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change z.1 ∈ compactCechRel F p
    have h2 := psi_rel F hF p _ h1
    have h3 := psi_g F hF p z.1 z.2
    have h4 := sub_mem h2 h3
    rwa [sub_sub_cancel] at h4
  · intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w, hw, hgw⟩ := g_sur F hF p z.1 z.2
    exact ⟨Submodule.Quotient.mk ⟨w, hw⟩, congrArg Submodule.Quotient.mk (Subtype.ext hgw)⟩

/-! ### Compact refinements -/

theorem compactRefinement [CompactSpace X] : CompactRefinementStatement X := by
  intro V
  have h : ∀ x : X, ∃ K : Set X, IsCompact K ∧ x ∈ interior K ∧ ∃ a, K ⊆ (V.set a : Set X) := by
    intro x
    obtain ⟨a, ha⟩ := V.covers x
    obtain ⟨K, hK, hx, hsub⟩ := exists_compact_subset (V.set a).2 ha
    exact ⟨K, hK, hx, a, hsub⟩
  choose K hK hx a ha using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun x => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s.card, fun i => ⟨K (s.equivFin.symm i).1, hK _⟩, ?_,
    fun i => a (s.equivFin.symm i).1, fun i => ha _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  refine Set.mem_iUnion.mpr ⟨s.equivFin ⟨y, hy⟩, ?_⟩
  change x ∈ K (s.equivFin.symm (s.equivFin ⟨y, hy⟩)).1
  rw [Equiv.symm_apply_apply]
  exact interior_subset hxy

end Supports

end ImplicitAtlas.Full.XP.CechOpenBasics

namespace ImplicitAtlas.Full.XP

/-- **Pardon A.4.1–A.4.5**: the alternating Čech complex, the empty space, finite covers, compact
supports and compact refinements. -/
theorem cech_open_basics :
    ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X],
      (∀ [IsEmpty X], EmptyCoverFinalStatement X ∧ EmptySpaceStatement R X) ∧
      (∀ F : OpenModule R X, CechComplexStatement F) ∧
      (∀ [CompactSpace X] (F : OpenModule R X),
          CompactRefinementStatement X ∧ FiniteCoversStatement F ∧ CompactSupportsStatement F) := by
  intro R X _ _ _
  refine ⟨?_, fun F => CechOpenBasics.cechComplex F, ?_⟩
  · intro _
    exact ⟨emptyCover_final X, CechOpenBasics.emptySpace R X⟩
  · intro _ F
    exact ⟨CechOpenBasics.compactRefinement, CechOpenBasics.finiteCovers F,
      CechOpenBasics.compactSupports F⟩

end ImplicitAtlas.Full.XP
end
