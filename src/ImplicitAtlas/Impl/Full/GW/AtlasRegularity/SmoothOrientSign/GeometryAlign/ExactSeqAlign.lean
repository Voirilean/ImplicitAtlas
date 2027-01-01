import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame

/-!
# Exact-Sequence Linear Algebra for `SmoothOrient.IndexFrame.Geometry` (Pardon B.13)

Pure linear-algebraic core of Steps 5–6 of `XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY`:
1. Equivalence-relation and rebase properties of `Identified` and `Aligned`.
2. Given two complex exact sequences `0 → H⁰ → Marks → Base g n → H¹ → 0` and two real exact
   sequences `0 → K₀ → Par m × Marks → Base g n → 0` with matching `H⁰` action on `ker π` and
   matching `H¹` quotient maps, constructs `A : Marks ≃ₗ[ℂ] Marks`, `G : Base g n ≃ₗ[ℂ] Base g n`,
   and `B : Par m →ₗ[ℝ] Marks` intertwining both exact sequences.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ExactSeqAlign
set_option maxHeartbeats 800000

section IdentifiedAlgebra

variable {m d : ℕ}

theorem identified_refl (a : ModelAt m d) : Identified a a :=
  ⟨ContinuousLinearEquiv.refl ℝ a.W, ContinuousLinearEquiv.refl ℝ a.Y,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem identified_symm {a b : ModelAt m d} (h : Identified a b) : Identified b a := by
  rcases h with ⟨P, R, hJ, hK, hD, hC, hF⟩
  refine ⟨P.symm, R.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; apply P.injective; simp [hJ]
  · intro y; apply R.injective; simp [hK]
  · intro w; apply R.injective; simp [hD]
  · intro w; apply R.injective; simp [hC]
  · intro q; apply P.injective; simp [hF]

theorem identified_trans {a b c : ModelAt m d} (hab : Identified a b) (hbc : Identified b c) :
    Identified a c := by
  rcases hab with ⟨P₁, R₁, hJ₁, hK₁, hD₁, hC₁, hF₁⟩
  rcases hbc with ⟨P₂, R₂, hJ₂, hK₂, hD₂, hC₂, hF₂⟩
  refine ⟨P₁.trans P₂, R₁.trans R₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; simp [hJ₁, hJ₂]
  · intro y; simp [hK₁, hK₂]
  · intro w; simp [hD₁, hD₂]
  · intro w; simp [hC₁, hC₂]
  · intro q; simp [hF₁, hF₂]

theorem identified_rebase {a b : ModelAt m d} (h : Identified a b) (F : Q m d ≃ₗ[ℝ] Q m d) :
    Identified (a.rebase F) (b.rebase F) := by
  rcases h with ⟨P, R, hJ, hK, hD, hC, hF⟩
  exact ⟨P, R, hJ, hK, hD, hC, fun q => hF (F q)⟩

theorem identified_change {a b : ModelAt m d} (h : Identified a b) (L : Par m ≃ₗ[ℝ] Par m) :
    Identified (a.change L) (b.change L) :=
  identified_rebase h (first L d)

theorem aligned_of_identified_left {a a' b : ModelAt m d}
    (ha : Identified a a') (hb : Aligned a' b) : Aligned a b := by
  rcases hb with ⟨A, B, S, hS, hS0, hS2, hid⟩
  exact ⟨A, B, S, hS, hS0, hS2, identified_trans ha hid⟩

theorem aligned_of_identified_right {a b b' : ModelAt m d}
    (ha : Aligned a b) (hb : Identified b b') : Aligned a b' := by
  rcases ha with ⟨A, B, S, hS, hS0, hS2, hid⟩
  refine ⟨A, B, S, hS, hS0, hS2, identified_trans hid ?_⟩
  exact identified_rebase (identified_rebase (identified_rebase hb _) _) _

/-- Strict operator conjugation plus explicit `(A, B, S)` frame matching implies `Aligned`. -/
theorem aligned_of_conj_frame {a b : ModelAt m d}
    (P : a.W ≃L[ℝ] b.W) (R : a.Y ≃L[ℝ] b.Y)
    (hJ : ∀ w, P (a.J.J w) = b.J.J (P w))
    (hK : ∀ y, R (a.K.J y) = b.K.J (R y))
    (hD : ∀ w, R (a.M.D w) = b.M.D (P w))
    (hC : ∀ w, R (a.M.C w) = b.M.C (P w))
    (A : Marks ≃ₗ[ℂ] Marks) (B : Par m →ₗ[ℝ] Marks)
    (S : Q m d →ₗ[ℝ] Q m d) (hS : ∀ v, S (S v) = 0)
    (hS0 : ∀ t, S (0, 0, t) = 0) (hS2 : ∀ v, (S v).2.2 = 0)
    (hF : ∀ q : Q m d,
      P (a.M.frame q).val =
        (b.M.frame (shear S hS 1
          (shear (markLift d B) (markLift_sq d B) 1 (adjust m d A q)))).val) :
    Aligned a b := by
  dsimp only [Aligned, Identified, ModelAt.rebase]
  exact ⟨A, B, S, hS, hS0, hS2, P, R, hJ, hK, hD, hC, hF⟩

end IdentifiedAlgebra

section ExactSequenceMatching

variable {g n m : ℕ}
variable {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0] [AddCommGroup H1] [Module ℂ H1]
variable {K0 : Type*} [AddCommGroup K0] [Module ℝ K0]

/-- Step 5–6 exact-sequence comparison: constructs complex isomorphisms `A : Marks ≃ₗ[ℂ] Marks`
and `G : Base g n ≃ₗ[ℂ] Base g n`, together with a real mark shift `B : Par m →ₗ[ℝ] Marks`,
intertwining both the complex sequences `0 → H⁰ → Marks → Base g n → H¹ → 0` and the real
sequences `0 → K₀ → Par m × Marks → Base g n → 0`. -/
theorem exists_exact_seq_align
    (ι₁ ι₂ : H0 →ₗ[ℂ] Marks) (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
    (ψ₁ ψ₂ : Marks →ₗ[ℂ] Base g n)
    (h_exM₁ : LinearMap.ker ψ₁ = LinearMap.range ι₁)
    (h_exM₂ : LinearMap.ker ψ₂ = LinearMap.range ι₂)
    (q₁ q₂ : Base g n →ₗ[ℂ] H1) (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂)
    (h_exB₁ : LinearMap.ker q₁ = LinearMap.range ψ₁)
    (h_exB₂ : LinearMap.ker q₂ = LinearMap.range ψ₂)
    (π : K0 →ₗ[ℝ] Par m) (θ₁ θ₂ : K0 →ₗ[ℝ] Marks)
    (h_kerπ : ∀ k : K0, π k = 0 → ∃ h : H0, θ₁ k = ι₁ h ∧ θ₂ k = ι₂ h)
    (r₁ r₂ : Par m →ₗ[ℝ] Base g n)
    (h_rel₁ : ∀ k : K0, r₁ (π k) + ψ₁ (θ₁ k) = 0)
    (h_rel₂ : ∀ k : K0, r₂ (π k) + ψ₂ (θ₂ k) = 0)
    (h_qagree : ∀ x : Par m, q₁ (r₁ x) = q₂ (r₂ x)) :
    ∃ (A : Marks ≃ₗ[ℂ] Marks) (G : Base g n ≃ₗ[ℂ] Base g n) (B : Par m →ₗ[ℝ] Marks),
      (∀ h : H0, A (ι₁ h) = ι₂ h) ∧
      (∀ p : Marks, G (ψ₁ p) = ψ₂ (A p)) ∧
      (∀ u : Base g n, q₂ (G u) = q₁ u) ∧
      (∀ k : K0, A (θ₁ k) + B (π k) = θ₂ k) ∧
      (∀ x : Par m, r₂ x + ψ₂ (B x) = G (r₁ x)) := by
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (LinearMap.range ι₁)
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (LinearMap.range ι₂)
  let eI : LinearMap.range ι₁ ≃ₗ[ℂ] LinearMap.range ι₂ :=
    (LinearEquiv.ofInjective ι₁ hι₁).symm.trans (LinearEquiv.ofInjective ι₂ hι₂)
  have hfin_I : Module.finrank ℂ (LinearMap.range ι₁) = Module.finrank ℂ (LinearMap.range ι₂) :=
    eI.finrank_eq
  have hfin_C : Module.finrank ℂ C₁ = Module.finrank ℂ C₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hC₂
    omega
  let eC : C₁ ≃ₗ[ℂ] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ hfin_C
  let pM₁ : (LinearMap.range ι₁ × C₁) ≃ₗ[ℂ] Marks := Submodule.prodEquivOfIsCompl _ _ hC₁
  let pM₂ : (LinearMap.range ι₂ × C₂) ≃ₗ[ℂ] Marks := Submodule.prodEquivOfIsCompl _ _ hC₂
  let A : Marks ≃ₗ[ℂ] Marks := (pM₁.symm.trans (eI.prod eC)).trans pM₂
  have hA_ι : ∀ h : H0, A (ι₁ h) = ι₂ h := by
    intro h
    have h1 : pM₁ (⟨ι₁ h, ⟨h, rfl⟩⟩, 0) = ι₁ h := by
      simp [pM₁, Submodule.prodEquivOfIsCompl]
    have h2 : pM₁.symm (ι₁ h) = (⟨ι₁ h, ⟨h, rfl⟩⟩, 0) := by
      apply pM₁.injective; simpa using h1.symm
    change pM₂ ((eI.prod eC) (pM₁.symm (ι₁ h))) = ι₂ h
    rw [h2]
    have heI : eI ⟨ι₁ h, ⟨h, rfl⟩⟩ = ⟨ι₂ h, ⟨h, rfl⟩⟩ := by
      have hsymm : (LinearEquiv.ofInjective ι₁ hι₁).symm ⟨ι₁ h, ⟨h, rfl⟩⟩ = h := by
        apply (LinearEquiv.ofInjective ι₁ hι₁).injective
        rw [LinearEquiv.apply_symm_apply]
        exact Subtype.ext rfl
      change (LinearEquiv.ofInjective ι₂ hι₂)
        ((LinearEquiv.ofInjective ι₁ hι₁).symm ⟨ι₁ h, ⟨h, rfl⟩⟩) = _
      rw [hsymm]; rfl
    simp [pM₂, Submodule.prodEquivOfIsCompl, heI]
  have hψ₁_inj : Function.Injective (ψ₁.domRestrict C₁) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxker : (x : Marks) ∈ LinearMap.ker ψ₁ := hx
    rw [h_exM₁] at hxker
    have hxbot : (x : Marks) ∈ LinearMap.range ι₁ ⊓ C₁ := ⟨hxker, x.2⟩
    rw [hC₁.inf_eq_bot] at hxbot
    exact Subtype.ext hxbot
  have hψ₂_inj : Function.Injective (ψ₂.domRestrict C₂) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxker : (x : Marks) ∈ LinearMap.ker ψ₂ := hx
    rw [h_exM₂] at hxker
    have hxbot : (x : Marks) ∈ LinearMap.range ι₂ ⊓ C₂ := ⟨hxker, x.2⟩
    rw [hC₂.inf_eq_bot] at hxbot
    exact Subtype.ext hxbot
  have hψ₁_range : LinearMap.range (ψ₁.domRestrict C₁) = LinearMap.range ψ₁ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    · rintro _ ⟨p, rfl⟩
      rcases pM₁.surjective p with ⟨⟨pI, pC⟩, hp⟩
      refine ⟨pC, ?_⟩
      have hker : ψ₁ pI.1 = 0 := by rw [← LinearMap.mem_ker, h_exM₁]; exact pI.2
      have hp' : pI.1 + pC.1 = p := hp
      rw [← hp', map_add, hker, zero_add]; rfl
  have hψ₂_range : LinearMap.range (ψ₂.domRestrict C₂) = LinearMap.range ψ₂ := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
    · rintro _ ⟨p, rfl⟩
      rcases pM₂.surjective p with ⟨⟨pI, pC⟩, hp⟩
      refine ⟨pC, ?_⟩
      have hker : ψ₂ pI.1 = 0 := by rw [← LinearMap.mem_ker, h_exM₂]; exact pI.2
      have hp' : pI.1 + pC.1 = p := hp
      rw [← hp', map_add, hker, zero_add]; rfl
  let eψ₁ : C₁ ≃ₗ[ℂ] LinearMap.range ψ₁ :=
    (LinearEquiv.ofInjective (ψ₁.domRestrict C₁) hψ₁_inj).trans (LinearEquiv.ofEq _ _ hψ₁_range)
  let eψ₂ : C₂ ≃ₗ[ℂ] LinearMap.range ψ₂ :=
    (LinearEquiv.ofInjective (ψ₂.domRestrict C₂) hψ₂_inj).trans (LinearEquiv.ofEq _ _ hψ₂_range)
  let eRange : LinearMap.range ψ₁ ≃ₗ[ℂ] LinearMap.range ψ₂ := (eψ₁.symm.trans eC).trans eψ₂
  obtain ⟨D₁, hD₁⟩ := Submodule.exists_isCompl (LinearMap.range ψ₁)
  obtain ⟨D₂, hD₂⟩ := Submodule.exists_isCompl (LinearMap.range ψ₂)
  have hq₁_inj : Function.Injective (q₁.domRestrict D₁) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxker : (x : Base g n) ∈ LinearMap.ker q₁ := hx
    rw [h_exB₁] at hxker
    have hxbot : (x : Base g n) ∈ LinearMap.range ψ₁ ⊓ D₁ := ⟨hxker, x.2⟩
    rw [hD₁.inf_eq_bot] at hxbot
    exact Subtype.ext hxbot
  have hq₂_inj : Function.Injective (q₂.domRestrict D₂) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxker : (x : Base g n) ∈ LinearMap.ker q₂ := hx
    rw [h_exB₂] at hxker
    have hxbot : (x : Base g n) ∈ LinearMap.range ψ₂ ⊓ D₂ := ⟨hxker, x.2⟩
    rw [hD₂.inf_eq_bot] at hxbot
    exact Subtype.ext hxbot
  have hq₁_surj : Function.Surjective (q₁.domRestrict D₁) := by
    intro y
    rcases hq₁ y with ⟨u, rfl⟩
    let pB₁ := Submodule.prodEquivOfIsCompl _ _ hD₁
    rcases pB₁.surjective u with ⟨⟨uK, uD⟩, hu⟩
    refine ⟨uD, ?_⟩
    have hker : q₁ uK.1 = 0 := by rw [← LinearMap.mem_ker, h_exB₁]; exact uK.2
    have hu' : uK.1 + uD.1 = u := hu
    rw [← hu', map_add, hker, zero_add]; rfl
  have hq₂_surj : Function.Surjective (q₂.domRestrict D₂) := by
    intro y
    rcases hq₂ y with ⟨u, rfl⟩
    let pB₂ := Submodule.prodEquivOfIsCompl _ _ hD₂
    rcases pB₂.surjective u with ⟨⟨uK, uD⟩, hu⟩
    refine ⟨uD, ?_⟩
    have hker : q₂ uK.1 = 0 := by rw [← LinearMap.mem_ker, h_exB₂]; exact uK.2
    have hu' : uK.1 + uD.1 = u := hu
    rw [← hu', map_add, hker, zero_add]; rfl
  let eq₁ : D₁ ≃ₗ[ℂ] H1 := LinearEquiv.ofBijective (q₁.domRestrict D₁) ⟨hq₁_inj, hq₁_surj⟩
  let eq₂ : D₂ ≃ₗ[ℂ] H1 := LinearEquiv.ofBijective (q₂.domRestrict D₂) ⟨hq₂_inj, hq₂_surj⟩
  let eD : D₁ ≃ₗ[ℂ] D₂ := eq₁.trans eq₂.symm
  let pB₁ : (LinearMap.range ψ₁ × D₁) ≃ₗ[ℂ] Base g n := Submodule.prodEquivOfIsCompl _ _ hD₁
  let pB₂ : (LinearMap.range ψ₂ × D₂) ≃ₗ[ℂ] Base g n := Submodule.prodEquivOfIsCompl _ _ hD₂
  let G : Base g n ≃ₗ[ℂ] Base g n := (pB₁.symm.trans (eRange.prod eD)).trans pB₂
  have hG_ψ : ∀ p : Marks, G (ψ₁ p) = ψ₂ (A p) := by
    intro p
    rcases pM₁.surjective p with ⟨⟨pI, pC⟩, rfl⟩
    have hker₁ : ψ₁ pI.1 = 0 := by rw [← LinearMap.mem_ker, h_exM₁]; exact pI.2
    have hker₂ : ψ₂ (eI pI).1 = 0 := by rw [← LinearMap.mem_ker, h_exM₂]; exact (eI pI).2
    have hA_val : A (pM₁ (pI, pC)) = (eI pI).1 + (eC pC).1 := by
      change pM₂ ((eI.prod eC) (pM₁.symm (pM₁ (pI, pC)))) = (eI pI).1 + (eC pC).1
      simp [pM₂, Submodule.prodEquivOfIsCompl]
    have hψ₁_val : ψ₁ (pM₁ (pI, pC)) = (eψ₁ pC).1 := by
      change ψ₁ (pI.1 + pC.1) = ψ₁ pC.1
      rw [map_add, hker₁, zero_add]
    have hB₁_symm : pB₁.symm (eψ₁ pC).1 = (eψ₁ pC, 0) := by
      apply pB₁.injective; simp [pB₁, Submodule.prodEquivOfIsCompl]
    rw [hA_val, map_add, hker₂, zero_add, hψ₁_val]
    change pB₂ ((eRange.prod eD) (pB₁.symm (eψ₁ pC).1)) = ψ₂ (eC pC).1
    rw [hB₁_symm]
    simp [pB₂, Submodule.prodEquivOfIsCompl, eRange, eψ₂]
  have hG_q : ∀ u : Base g n, q₂ (G u) = q₁ u := by
    intro u
    rcases pB₁.surjective u with ⟨⟨uK, uD⟩, rfl⟩
    have hker₁ : q₁ uK.1 = 0 := by rw [← LinearMap.mem_ker, h_exB₁]; exact uK.2
    have hker₂ : q₂ (eRange uK).1 = 0 := by rw [← LinearMap.mem_ker, h_exB₂]; exact (eRange uK).2
    have hG_val : G (pB₁ (uK, uD)) = (eRange uK).1 + (eD uD).1 := by
      change pB₂ ((eRange.prod eD) (pB₁.symm (pB₁ (uK, uD)))) = (eRange uK).1 + (eD uD).1
      simp [pB₂, Submodule.prodEquivOfIsCompl]
    rw [hG_val, map_add, hker₂, zero_add]
    change q₂ (eq₂.symm (eq₁ uD)).1 = q₁ (uK.1 + uD.1)
    rw [map_add, hker₁, zero_add]
    exact eq₂.apply_symm_apply _
  let Φ : Par m →ₗ[ℝ] Base g n := (G.toLinearMap.restrictScalars ℝ).comp r₁ - r₂
  have hΦ_mem : ∀ x : Par m, Φ x ∈ LinearMap.range ψ₂ := by
    intro x
    rw [← h_exB₂, LinearMap.mem_ker]
    change q₂ (G (r₁ x) - r₂ x) = 0
    rw [map_sub, hG_q, h_qagree, sub_self]
  let Φ_lift : Par m →ₗ[ℝ] Marks :=
    { toFun := fun x => (eψ₂.symm ⟨Φ x, hΦ_mem x⟩).1
      map_add' := fun x y => by
        dsimp only
        have h : (⟨Φ (x + y), hΦ_mem (x + y)⟩ : LinearMap.range ψ₂) =
            ⟨Φ x, hΦ_mem x⟩ + ⟨Φ y, hΦ_mem y⟩ := Subtype.ext (map_add Φ x y)
        rw [h, map_add]; rfl
      map_smul' := fun c x => by
        dsimp only
        have h : (⟨Φ (c • x), hΦ_mem (c • x)⟩ : LinearMap.range ψ₂) =
            c • (⟨Φ x, hΦ_mem x⟩ : LinearMap.range ψ₂) := Subtype.ext (map_smul Φ c x)
        rw [h]
        exact congrArg Subtype.val ((eψ₂.symm.restrictScalars ℝ).map_smul c ⟨Φ x, hΦ_mem x⟩) }
  have hψ₂_lift : ∀ x : Par m, ψ₂ (Φ_lift x) = Φ x := by
    intro x
    change (eψ₂ (eψ₂.symm ⟨Φ x, hΦ_mem x⟩)).1 = Φ x
    rw [eψ₂.apply_symm_apply]
  let δK : K0 →ₗ[ℝ] Marks := θ₂ - (A.toLinearMap.restrictScalars ℝ).comp θ₁
  have hδK_ker : LinearMap.ker π ≤ LinearMap.ker δK := by
    intro k hk
    rw [LinearMap.mem_ker] at hk ⊢
    rcases h_kerπ k hk with ⟨h, h1, h2⟩
    change θ₂ k - A (θ₁ k) = 0
    rw [h1, h2, hA_ι h, sub_self]
  let B₀ : LinearMap.range π →ₗ[ℝ] Marks :=
    (Submodule.liftQ (LinearMap.ker π) δK hδK_ker).comp
      (LinearMap.quotKerEquivRange π).symm.toLinearMap
  have hB₀_app : ∀ k : K0, B₀ ⟨π k, ⟨k, rfl⟩⟩ = θ₂ k - A (θ₁ k) := by
    intro k
    have hq : (LinearMap.quotKerEquivRange π).symm ⟨π k, ⟨k, rfl⟩⟩ =
        Submodule.Quotient.mk k := by
      apply (LinearMap.quotKerEquivRange π).injective; simp
    change Submodule.liftQ (LinearMap.ker π) δK hδK_ker
      ((LinearMap.quotKerEquivRange π).symm ⟨π k, ⟨k, rfl⟩⟩) = θ₂ k - A (θ₁ k)
    rw [hq]; rfl
  have hψ₂_B₀ : ∀ x : LinearMap.range π, ψ₂ (B₀ x) = Φ x.1 := by
    rintro ⟨_, ⟨k, rfl⟩⟩
    rw [hB₀_app k]
    have h1 : ψ₁ (θ₁ k) = -r₁ (π k) := eq_neg_of_add_eq_zero_right (h_rel₁ k)
    have h2 : ψ₂ (θ₂ k) = -r₂ (π k) := eq_neg_of_add_eq_zero_right (h_rel₂ k)
    change ψ₂ (θ₂ k - A (θ₁ k)) = G (r₁ (π k)) - r₂ (π k)
    rw [map_sub, h2, ← hG_ψ, h1, map_neg]; abel
  obtain ⟨W_T, hW_T⟩ := Submodule.exists_isCompl (LinearMap.range π)
  let pT : (LinearMap.range π × W_T) ≃ₗ[ℝ] Par m := Submodule.prodEquivOfIsCompl _ _ hW_T
  let B : Par m →ₗ[ℝ] Marks :=
    (B₀.coprod (Φ_lift.domRestrict W_T)).comp pT.symm.toLinearMap
  refine ⟨A, G, B, hA_ι, hG_ψ, hG_q, ?_, ?_⟩
  · intro k
    have h1 : pT.symm (π k) = (⟨π k, ⟨k, rfl⟩⟩, 0) := by
      apply pT.injective; simp [pT, Submodule.prodEquivOfIsCompl]
    have hB : B (π k) = θ₂ k - A (θ₁ k) := by
      change (B₀.coprod (Φ_lift.domRestrict W_T)) (pT.symm (π k)) = θ₂ k - A (θ₁ k)
      rw [h1]; simp [hB₀_app k]
    rw [hB]; abel
  · intro x
    rcases pT.surjective x with ⟨⟨xR, xW⟩, rfl⟩
    have hB : B (pT (xR, xW)) = B₀ xR + Φ_lift xW.1 := by
      change (B₀.coprod (Φ_lift.domRestrict W_T)) (pT.symm (pT (xR, xW))) = B₀ xR + Φ_lift xW.1
      simp
    have hx : pT (xR, xW) = xR.1 + xW.1 := rfl
    rw [hB, map_add, hψ₂_B₀ xR, hψ₂_lift xW.1, ← map_add Φ, ← hx]
    change r₂ (pT (xR, xW)) + (G (r₁ (pT (xR, xW))) - r₂ (pT (xR, xW))) = G (r₁ (pT (xR, xW)))
    abel

end ExactSequenceMatching

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryAlign.ExactSeqAlign
