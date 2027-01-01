import Mathlib

/-!
# Linear-Algebraic Site Selection for Kernel Evaluation

Pure finite-dimensional linear algebra used to construct `EvaluationSites`
(Pardon arXiv:1309.2370v6, B.7.3) with no geometric dependencies:
- Choosing a complement `small ≤ E'` separating the image of `w.K` in `E`;
- Inductively choosing evaluation sites `q : Fin h → S` and hyperplanes `sub : Fin h → Submodule ℝ V`
  so that the quotient evaluation map on `K₀ = ker (coeff|_{w.K})` is bijective;
- Combining both factors via a short-exact-sequence split.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.SiteSelect

/-- If `f₂ : K →ₗ[ℝ] B` is surjective and `f₁` restricts to a bijection on `ker f₂`,
then `(f₁, f₂) : K →ₗ[ℝ] A × B` is bijective. -/
lemma bijective_prod_of_surj_ker
    {K A B : Type*} [AddCommGroup K] [Module ℝ K]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (f₁ : K →ₗ[ℝ] A) (f₂ : K →ₗ[ℝ] B)
    (hf₂ : Function.Surjective f₂)
    (hf₁ : Function.Bijective (f₁.comp (LinearMap.ker f₂).subtype)) :
    Function.Bijective (f₁.prod f₂) := by
  constructor
  · intro x y hxy
    have hsub : (f₁.prod f₂) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have h2 : x - y ∈ LinearMap.ker f₂ := by
      rw [LinearMap.mem_ker]
      exact congrArg Prod.snd hsub
    have h1 : (f₁.comp (LinearMap.ker f₂).subtype) ⟨x - y, h2⟩ =
        (f₁.comp (LinearMap.ker f₂).subtype) 0 := by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_zero]
      exact congrArg Prod.fst hsub
    have hz : (⟨x - y, h2⟩ : LinearMap.ker f₂) = 0 := hf₁.1 h1
    exact sub_eq_zero.mp (congrArg Subtype.val hz)
  · rintro ⟨a, b⟩
    obtain ⟨x₂, hx₂⟩ := hf₂ b
    obtain ⟨x₁, hx₁⟩ := hf₁.2 (a - f₁ x₂)
    refine ⟨x₂ + x₁.val, Prod.ext ?_ ?_⟩
    · change f₁ (x₂ + x₁.val) = a
      rw [map_add]
      have hx1' : f₁ x₁.val = a - f₁ x₂ := hx₁
      rw [hx1', add_sub_cancel]
    · change f₂ (x₂ + x₁.val) = b
      rw [map_add, LinearMap.mem_ker.mp x₁.property, add_zero, hx₂]

/-- Given `cK : K →ₗ[ℝ] E` and `E' ≤ E` with `range cK ⊔ E' = ⊤`, there exists a submodule
`small ≤ E'` such that `small.mkQ ∘ cK` is surjective with kernel equal to `ker cK`. -/
lemma exists_small_complement
    {K E : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup E] [Module ℝ E]
    (cK : K →ₗ[ℝ] E) (E' : Submodule ℝ E)
    (hsup : LinearMap.range cK ⊔ E' = ⊤) :
    ∃ small : Submodule ℝ E, small ≤ E' ∧
      Function.Surjective (small.mkQ.comp cK) ∧
      LinearMap.ker (small.mkQ.comp cK) = LinearMap.ker cK := by
  let R := LinearMap.range cK
  let U : Submodule ℝ E' := (R ⊓ E').comap E'.subtype
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  let small : Submodule ℝ E := W.map E'.subtype
  have hle : small ≤ E' := by
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  have hdisj : R ⊓ small = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxR, ⟨w, hwW, rfl⟩⟩
    have hwU : w ∈ U := ⟨hxR, w.property⟩
    have hwbot : w ∈ U ⊓ W := ⟨hwU, hwW⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hwbot
    simp [hwbot]
  have hsupE' : (R ⊓ E') ⊔ small = E' := by
    apply le_antisymm
    · exact sup_le inf_le_right hle
    · intro x hx
      have hmem : (⟨x, hx⟩ : E') ∈ U ⊔ W := by
        rw [hW.sup_eq_top]
        trivial
      rcases Submodule.mem_sup.mp hmem with ⟨u, hu, w, hw, huw⟩
      have hx' : u.val + w.val = x := congrArg Subtype.val huw
      rw [← hx']
      exact Submodule.add_mem_sup hu ⟨w, hw, rfl⟩
  have hsupTop : R ⊔ small = ⊤ := by
    calc R ⊔ small = (R ⊔ (R ⊓ E')) ⊔ small := by rw [sup_inf_self]
      _ = R ⊔ ((R ⊓ E') ⊔ small) := sup_assoc _ _ _
      _ = R ⊔ E' := by rw [hsupE']
      _ = ⊤ := hsup
  refine ⟨small, hle, ?_, ?_⟩
  · intro q
    obtain ⟨e, rfl⟩ := Submodule.mkQ_surjective small q
    have he : e ∈ R ⊔ small := by rw [hsupTop]; trivial
    rcases Submodule.mem_sup.mp he with ⟨r, ⟨κ, rfl⟩, s, hs, hrs⟩
    refine ⟨κ, ?_⟩
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [← hrs, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero small).mpr hs, add_zero]
  · ext κ
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      have hmem : cK κ ∈ R ⊓ small := ⟨⟨κ, rfl⟩, h⟩
      rw [hdisj, Submodule.mem_bot] at hmem
      exact hmem
    · intro h
      rw [h]
      exact small.zero_mem

/-- For any finite-dimensional real vector space `K₀` of dimension `n` and any family of
linear maps `ev : S → K₀ →ₗ[ℝ] V` separating points of `K₀`, there exist `q : Fin n → S`
and `sub : Fin n → Submodule ℝ V` such that `κ ↦ (i ↦ (sub i).mkQ (ev (q i) κ))` is bijective. -/
lemma exists_sites_on_kernel :
    ∀ (n : ℕ) {K₀ S V : Type*} [AddCommGroup K₀] [Module ℝ K₀] [FiniteDimensional ℝ K₀]
      [AddCommGroup V] [Module ℝ V]
      (ev : S → K₀ →ₗ[ℝ] V),
      Module.finrank ℝ K₀ = n →
      (∀ κ : K₀, (∀ z : S, ev z κ = 0) → κ = 0) →
      ∃ (q : Fin n → S) (sub : Fin n → Submodule ℝ V),
        Function.Bijective (fun κ : K₀ => fun i : Fin n => (sub i).mkQ (ev (q i) κ)) := by
  intro n
  induction n with
  | zero =>
    intro K₀ S V _ _ _ _ _ ev hdim _
    haveI : Subsingleton K₀ := Module.finrank_zero_iff.mp hdim
    refine ⟨Fin.elim0, Fin.elim0, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro y
      exact ⟨0, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro K₀ S V _ _ _ _ _ ev hdim hsep
    have hpos : 0 < Module.finrank ℝ K₀ := by omega
    haveI : Nontrivial K₀ := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨κ₀, hκ₀⟩ := exists_ne (0 : K₀)
    have hex : ∃ z : S, ev z κ₀ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hκ₀ (hsep κ₀ h)
    obtain ⟨z₀, hz₀⟩ := hex
    let L₀ : Submodule ℝ V := Submodule.span ℝ {ev z₀ κ₀}
    obtain ⟨H, hH⟩ := Submodule.exists_isCompl L₀
    let ψ₀ : K₀ →ₗ[ℝ] V ⧸ H := H.mkQ.comp (ev z₀)
    have hψ₀_surj : Function.Surjective ψ₀ := by
      intro w
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective H w
      have hv : v ∈ L₀ ⊔ H := by rw [hH.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨u, hu, h', hh', huv⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      refine ⟨c • κ₀, ?_⟩
      simp only [ψ₀, LinearMap.comp_apply, map_smul, Submodule.mkQ_apply]
      rw [← huv, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero H).mpr hh', add_zero]
      rfl
    have hfinH : Module.finrank ℝ (V ⧸ H) = 1 := by
      let e : (V ⧸ H) ≃ₗ[ℝ] L₀ := Submodule.quotientEquivOfIsCompl H L₀ hH.symm
      rw [e.finrank_eq]
      exact finrank_span_singleton hz₀
    let K₁ : Submodule ℝ K₀ := LinearMap.ker ψ₀
    have hdimK₁ : Module.finrank ℝ K₁ = n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ₀
      have hrange : LinearMap.range ψ₀ = ⊤ := LinearMap.range_eq_top.mpr hψ₀_surj
      rw [hrange, finrank_top, hfinH, hdim] at hrn
      dsimp only [K₁]
      omega
    have hsep₁ : ∀ κ : K₁, (∀ z : S, (ev z).comp K₁.subtype κ = 0) → κ = 0 := by
      intro κ hκ
      exact Subtype.ext (hsep κ.val hκ)
    obtain ⟨q', sub', hbij'⟩ := ih (fun z => (ev z).comp K₁.subtype) hdimK₁ hsep₁
    let q : Fin (n + 1) → S := Fin.cases z₀ q'
    let sub : Fin (n + 1) → Submodule ℝ V := Fin.cases H sub'
    refine ⟨q, sub, ?_, ?_⟩
    · intro x y hxy
      have h0 : ψ₀ (x - y) = 0 := by
        have h := congrFun hxy 0
        change H.mkQ (ev z₀ x) = H.mkQ (ev z₀ y) at h
        rw [map_sub, sub_eq_zero]
        exact h
      have hmem : x - y ∈ K₁ := h0
      have hsucc : (fun j : Fin n => (sub' j).mkQ ((ev (q' j)).comp K₁.subtype ⟨x - y, hmem⟩)) =
          (fun j : Fin n => (sub' j).mkQ ((ev (q' j)).comp K₁.subtype 0)) := by
        funext j
        have h := congrFun hxy j.succ
        change (sub' j).mkQ (ev (q' j) x) = (sub' j).mkQ (ev (q' j) y) at h
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, map_sub, map_zero, sub_eq_zero]
        exact h
      have hz := hbij'.1 hsucc
      exact sub_eq_zero.mp (congrArg Subtype.val hz)
    · intro y
      obtain ⟨x₀, hx₀⟩ := hψ₀_surj (y 0)
      let y_succ : ∀ j : Fin n, V ⧸ sub' j := fun j => y j.succ
      let y' : ∀ j : Fin n, V ⧸ sub' j := fun j => y_succ j - (sub' j).mkQ (ev (q' j) x₀)
      obtain ⟨x₁, hx₁⟩ := hbij'.2 y'
      refine ⟨x₀ + x₁.val, funext (Fin.cases ?_ ?_)⟩
      · change H.mkQ (ev z₀ (x₀ + x₁.val)) = y 0
        have hx10 : H.mkQ (ev z₀ x₁.val) = 0 := x₁.property
        rw [map_add, map_add, hx10, add_zero]
        exact hx₀
      · intro j
        change (sub' j).mkQ (ev (q' j) (x₀ + x₁.val)) = y_succ j
        have hj : (sub' j).mkQ (ev (q' j) x₁.val) = y' j := congrFun hx₁ j
        rw [map_add, map_add, hj]
        dsimp only [y']
        abel

end ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.SiteSelect
