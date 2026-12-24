import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Homology
import ImplicitAtlas.Impl.Full.WT.StableInput.Small

/-! `H₁` of a complex torus `ℂ ⧸ Γ` has rank at most two: every singular `1`-cycle is homologous to
a rational combination of the two straight loops along the periods (Hatcher §1.1, §1.3, §2.A). -/

open Set Filter CategoryTheory
open scoped Topology unitInterval NNReal
open VFC VFC.BarySubdiv
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

namespace H1Torus

variable (Γ : AddSubgroup ℂ)

/-- The projection `ℂ → ℂ ⧸ Γ`. -/
def proj : C(ℂ, ℂ ⧸ Γ) := ⟨QuotientAddGroup.mk, continuous_quotient_mk'⟩

/-- The straight segment from `u` to `v`. -/
def line (u v : ℂ) : C(I, ℂ) :=
  ⟨fun t => (1 - (t : ℝ)) • u + (t : ℝ) • v, by fun_prop⟩

/-- The image of a straight segment in the torus. -/
def edge (u v : ℂ) : C(I, ℂ ⧸ Γ) := (proj Γ).comp (line u v)

theorem triangle (x y z : ℂ) :
    ch (edge Γ x y) + ch (edge Γ y z) - ch (edge Γ x z)
      ∈ (B1 : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1)) := by
  let τ : C(DeltaQ 2, ℂ) :=
    ⟨fun u => ((u.val (0 : Fin 3) : ℝ≥0) : ℝ) • x + ((u.val (1 : Fin 3) : ℝ≥0) : ℝ) • y
      + ((u.val (2 : Fin 3) : ℝ≥0) : ℝ) • z, by
      have h (j : Fin 3) : Continuous fun u : DeltaQ 2 => ((u.val j : ℝ≥0) : ℝ) :=
        NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)
      exact (((h 0).smul continuous_const).add ((h 1).smul continuous_const)).add
        ((h 2).smul continuous_const)⟩
  have hu (u : DeltaQ 1) : ((u.val (0 : Fin 2) : ℝ≥0) : ℝ) = 1 - (toI u : ℝ) := by
    have h : ∑ i : Fin 2, (u.val i : ℝ≥0) = 1 := u.property
    rw [Fin.sum_univ_two] at h
    have h' : ((u.val (0 : Fin 2) : ℝ≥0) : ℝ) + ((u.val (1 : Fin 2) : ℝ≥0) : ℝ) = 1 := by
      exact_mod_cast h
    show _ = 1 - ((u.val (1 : Fin 2) : ℝ≥0) : ℝ)
    linarith
  have val (i : Fin 3) (u : DeltaQ 1) (j : Fin 3) : (cofaceTop 1 i u).val j =
      (if i.succAbove (0 : Fin 2) = j then u.val (0 : Fin 2) else 0)
        + (if i.succAbove (1 : Fin 2) = j then u.val (1 : Fin 2) else 0) := by
    rw [cofaceTop_val]
    exact Fin.sum_univ_two _
  have face (i : Fin 3) (p q : ℂ) (h : ∀ u : DeltaQ 1,
        τ (cofaceTop 1 i u) = (1 - (toI u : ℝ)) • p + (toI u : ℝ) • q) :
      ((proj Γ).comp τ).comp (cofaceTop 1 i) = (edge Γ p q).comp toI :=
    ContinuousMap.ext fun u => congrArg (proj Γ) (h u)
  have key (i : Fin 3) (u : DeltaQ 1) : τ (cofaceTop 1 i u) =
      (((cofaceTop 1 i u).val (0 : Fin 3) : ℝ≥0) : ℝ) • x
        + (((cofaceTop 1 i u).val (1 : Fin 3) : ℝ≥0) : ℝ) • y
        + (((cofaceTop 1 i u).val (2 : Fin 3) : ℝ≥0) : ℝ) • z := rfl
  have f0 (u : DeltaQ 1) : τ (cofaceTop 1 0 u) = (1 - (toI u : ℝ)) • y + (toI u : ℝ) • z := by
    have a : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
    have b : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    rw [key, val, val, val, a, b]
    simp [hu u]
    exact Or.inl rfl
  have f1 (u : DeltaQ 1) : τ (cofaceTop 1 1 u) = (1 - (toI u : ℝ)) • x + (toI u : ℝ) • z := by
    have a : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
    have b : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
    rw [key, val, val, val, a, b]
    simp [hu u]
    exact Or.inl rfl
  have f2 (u : DeltaQ 1) : τ (cofaceTop 1 2 u) = (1 - (toI u : ℝ)) • x + (toI u : ℝ) • y := by
    have a : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := by decide
    have b : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := by decide
    rw [key, val, val, val, a, b]
    simp [hu u]
    exact Or.inl rfl
  have := bd2_mem ((proj Γ).comp τ)
  rw [face 0 y z f0, face 1 x z f1, face 2 x y f2] at this
  unfold ch
  convert this using 1
  abel

theorem edge_translate {g : ℂ} (hg : g ∈ Γ) (p q : ℂ) : edge Γ (g + p) (g + q) = edge Γ p q := by
  refine ContinuousMap.ext fun t => ?_
  show (QuotientAddGroup.mk (line (g + p) (g + q) t) : ℂ ⧸ Γ) = QuotientAddGroup.mk (line p q t)
  have h : line (g + p) (g + q) t = g + line p q t := by
    show (1 - (t : ℝ)) • (g + p) + (t : ℝ) • (g + q)
      = g + ((1 - (t : ℝ)) • p + (t : ℝ) • q)
    module
  rw [h, QuotientAddGroup.eq]
  have e : -(g + line p q t) + line p q t = -g := by abel
  rw [e]
  exact Γ.neg_mem hg

theorem edge_add {g : ℂ} (hg : g ∈ Γ) (h : ℂ) :
    ch (edge Γ 0 g) + ch (edge Γ 0 h) - ch (edge Γ 0 (g + h))
      ∈ (B1 : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1)) := by
  have e : edge Γ g (g + h) = edge Γ 0 h := by
    simpa using edge_translate Γ hg 0 h
  rw [← e]
  exact triangle Γ 0 g (g + h)

theorem homotopic_edge (ζ : C(I, ℂ)) :
    ch ((proj Γ).comp ζ) - ch (edge Γ (ζ 0) (ζ 1))
      ∈ (B1 : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1)) := by
  let m : C(I × I, ℂ) :=
    ⟨fun p => (1 - (p.1 : ℝ)) • ζ p.2 + (p.1 : ℝ) • line (ζ 0) (ζ 1) p.2, by fun_prop⟩
  refine homotopy_mem ((proj Γ).comp m) (proj Γ (ζ 0)) (proj Γ (ζ 1)) (fun s => ?_) (fun s => ?_)
    ((proj Γ).comp ζ) (edge Γ (ζ 0) (ζ 1)) (fun t => ?_) (fun t => ?_)
  · refine congrArg (proj Γ) ?_
    show (1 - (s : ℝ)) • ζ 0 + (s : ℝ) • ((1 - ((0 : I) : ℝ)) • ζ 0 + ((0 : I) : ℝ) • ζ 1) = ζ 0
    rw [Set.Icc.coe_zero]
    module
  · refine congrArg (proj Γ) ?_
    show (1 - (s : ℝ)) • ζ 1 + (s : ℝ) • ((1 - ((1 : I) : ℝ)) • ζ 0 + ((1 : I) : ℝ) • ζ 1) = ζ 1
    rw [Set.Icc.coe_one]
    module
  · refine congrArg (proj Γ) ?_
    show (1 - ((0 : I) : ℝ)) • ζ t + ((0 : I) : ℝ) • line (ζ 0) (ζ 1) t = ζ t
    rw [Set.Icc.coe_zero]
    module
  · refine congrArg (proj Γ) ?_
    show (1 - ((1 : I) : ℝ)) • ζ t + ((1 : I) : ℝ) • line (ζ 0) (ζ 1) t = line (ζ 0) (ζ 1) t
    rw [Set.Icc.coe_one]
    module

theorem exists_sep (w1 w2 : ℂ) (hω : w1.re * w2.im - w1.im * w2.re ≠ 0)
    (hΓ : ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ g ∈ Γ, ‖g‖ < ρ → g = 0 := by
  let a : ℂ → ℝ := fun z => (z.re * w2.im - z.im * w2.re) / (w1.re * w2.im - w1.im * w2.re)
  let b : ℂ → ℝ := fun z => (w1.re * z.im - w1.im * z.re) / (w1.re * w2.im - w1.im * w2.re)
  have ha : Continuous a := by fun_prop
  have hb : Continuous b := by fun_prop
  have ho : IsOpen {z : ℂ | |a z| < 1 ∧ |b z| < 1} :=
    (isOpen_lt ha.abs continuous_const).inter (isOpen_lt hb.abs continuous_const)
  obtain ⟨ρ, ρpos, h⟩ := Metric.isOpen_iff.1 ho 0 (by simp [a, b])
  refine ⟨ρ, ρpos, fun g hg hn => ?_⟩
  obtain ⟨m, n, rfl⟩ := (hΓ g).1 hg
  have hm := h (mem_ball_zero_iff.2 hn)
  have ea : a ((m : ℂ) * w1 + (n : ℂ) * w2) = m := by
    show (((m : ℂ) * w1 + (n : ℂ) * w2).re * w2.im - ((m : ℂ) * w1 + (n : ℂ) * w2).im * w2.re)
      / (w1.re * w2.im - w1.im * w2.re) = m
    rw [div_eq_iff hω]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    ring
  have eb : b ((m : ℂ) * w1 + (n : ℂ) * w2) = n := by
    show (w1.re * ((m : ℂ) * w1 + (n : ℂ) * w2).im - w1.im * ((m : ℂ) * w1 + (n : ℂ) * w2).re)
      / (w1.re * w2.im - w1.im * w2.re) = n
    rw [div_eq_iff hω]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im]
    ring
  have m0 : m = 0 := by
    have h1 : |a ((m : ℂ) * w1 + (n : ℂ) * w2)| < 1 := hm.1
    rw [ea] at h1
    have h2 : |m| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  have n0 : n = 0 := by
    have h1 : |b ((m : ℂ) * w1 + (n : ℂ) * w2)| < 1 := hm.2
    rw [eb] at h1
    have h2 : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 h2
  simp [m0, n0]

theorem exists_lift {ρ : ℝ} (sep : ∀ g ∈ Γ, ‖g‖ < ρ → g = 0) (p : ℂ) (Q : C(I, ℂ ⧸ Γ))
    (hQ : ∀ t, Q t ∈ proj Γ '' Metric.ball p (ρ / 2)) :
    ∃ ζ : C(I, ℂ), (proj Γ).comp ζ = Q := by
  choose ζ hσ hσQ using hQ
  have inj : ∀ a ∈ Metric.ball p (ρ / 2), ∀ b ∈ Metric.ball p (ρ / 2),
      proj Γ a = proj Γ b → a = b := by
    intro a ha b hb h
    have h' : -a + b ∈ Γ := QuotientAddGroup.eq.1 h
    have := sep _ h' (by
      have h1 := mem_ball_iff_norm.1 ha
      have h2 := mem_ball_iff_norm.1 hb
      have e : -a + b = (b - p) - (a - p) := by ring
      rw [e]
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith))
    exact neg_add_eq_zero.1 this
  refine ⟨⟨ζ, continuous_def.2 fun O hO => ?_⟩, ContinuousMap.ext fun t => hσQ t⟩
  have e : ζ ⁻¹' O = Q ⁻¹' (proj Γ '' (O ∩ Metric.ball p (ρ / 2))) := by
    ext t
    constructor
    · exact fun h => ⟨ζ t, ⟨h, hσ t⟩, hσQ t⟩
    · rintro ⟨w, ⟨hw, hwb⟩, h⟩
      have : w = ζ t := inj w hwb (ζ t) (hσ t) (h.trans (hσQ t).symm)
      show ζ t ∈ O
      exact this ▸ hw
  rw [e]
  exact (QuotientAddGroup.isOpenMap_coe _ (hO.inter Metric.isOpen_ball)).preimage Q.continuous

/-- Every singular `1`-cycle of the torus is homologous to a combination of the two period loops. -/
theorem cycles_mem (w1 w2 : ℂ) (hω : w1.re * w2.im - w1.im * w2.re ≠ 0)
    (hΓ : ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2)
    (z : (CQ (ℂ ⧸ Γ)).X 1) (hz : (CQ (ℂ ⧸ Γ)).d 1 0 z = 0) :
    z ∈ Submodule.span ℚ (range ![ch (edge Γ 0 w1), ch (edge Γ 0 w2)]) ⊔ B1 := by
  set E : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1) :=
    Submodule.span ℚ (range ![ch (edge Γ 0 w1), ch (edge Γ 0 w2)]) with hE
  have inB {c : (CQ (ℂ ⧸ Γ)).X 1} (h : c ∈ (B1 : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1))) :
      c ∈ E ⊔ B1 := Submodule.mem_sup_right h
  have zero : ch (edge Γ 0 0) ∈ (B1 : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1)) := by
    have h := edge_add Γ Γ.zero_mem 0
    rwa [add_zero, add_sub_cancel_right] at h
  let H : AddSubgroup ℂ :=
    { carrier := {g | g ∈ Γ ∧ ch (edge Γ 0 g) ∈ E ⊔ B1}
      zero_mem' := ⟨Γ.zero_mem, inB zero⟩
      add_mem' := by
        intro a b ha hb
        refine ⟨Γ.add_mem ha.1 hb.1, ?_⟩
        have := (E ⊔ B1).sub_mem ((E ⊔ B1).add_mem ha.2 hb.2) (inB (edge_add Γ ha.1 b))
        convert this using 1
        abel
      neg_mem' := by
        intro a ha
        refine ⟨Γ.neg_mem ha.1, ?_⟩
        have h := edge_add Γ ha.1 (-a)
        rw [add_neg_cancel] at h
        have := (E ⊔ B1).sub_mem ((E ⊔ B1).add_mem (inB h) (inB zero)) ha.2
        convert this using 1
        abel }
  have gen : ∀ g ∈ Γ, ch (edge Γ 0 g) ∈ E ⊔ B1 := by
    intro g hg
    have h1 : w1 ∈ H := ⟨(hΓ w1).2 ⟨1, 0, by simp⟩,
      Submodule.mem_sup_left (Submodule.subset_span ⟨0, rfl⟩)⟩
    have h2 : w2 ∈ H := ⟨(hΓ w2).2 ⟨0, 1, by simp⟩,
      Submodule.mem_sup_left (Submodule.subset_span ⟨1, rfl⟩)⟩
    obtain ⟨a, b, rfl⟩ := (hΓ g).1 hg
    have : (a : ℂ) * w1 + (b : ℂ) * w2 ∈ H := by
      rw [← zsmul_eq_mul, ← zsmul_eq_mul]
      exact H.add_mem (H.zsmul_mem h1 a) (H.zsmul_mem h2 b)
    exact this.2
  have surj : Function.Surjective (QuotientAddGroup.mk : ℂ → ℂ ⧸ Γ) :=
    QuotientAddGroup.mk_surjective
  let s : ℂ ⧸ Γ → ℂ := Function.surjInv surj
  have hs (x : ℂ ⧸ Γ) : (QuotientAddGroup.mk (s x) : ℂ ⧸ Γ) = x := Function.surjInv_eq surj x
  let κ (x : ℂ ⧸ Γ) : (CQ (ℂ ⧸ Γ)).X 1 := ch (edge Γ 0 (s x))
  have key (u : ℂ) : ch (edge Γ 0 u) - κ (proj Γ u) ∈ E ⊔ B1 := by
    have hg : u - s (proj Γ u) ∈ Γ := by
      have h : (QuotientAddGroup.mk (s (proj Γ u)) : ℂ ⧸ Γ) = QuotientAddGroup.mk u := hs _
      rw [QuotientAddGroup.eq] at h
      simpa [sub_eq_neg_add] using h
    have h := inB (edge_add Γ hg (s (proj Γ u)))
    rw [sub_add_cancel] at h
    have := (E ⊔ B1).sub_mem (gen _ hg) h
    convert this using 1
    show ch (edge Γ 0 u) - ch (edge Γ 0 (s (proj Γ u))) = _
    abel
  have lifted (ζ : C(I, ℂ)) :
      ch ((proj Γ).comp ζ) - (κ (proj Γ (ζ 1)) - κ (proj Γ (ζ 0))) ∈ E ⊔ B1 := by
    have := (E ⊔ B1).add_mem ((E ⊔ B1).add_mem (inB (homotopic_edge Γ ζ))
      (inB (triangle Γ 0 (ζ 0) (ζ 1)))) ((E ⊔ B1).sub_mem (key (ζ 1)) (key (ζ 0)))
    convert this using 1
    abel
  obtain ⟨ρ, ρpos, sep⟩ := exists_sep Γ w1 w2 hω hΓ
  have path : ∀ γ : C(I, ℂ ⧸ Γ), ch γ - (κ (γ 1) - κ (γ 0)) ∈ E ⊔ B1 := by
    intro γ
    obtain ⟨t, t0, tm, ⟨N, tN⟩, hj⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun p : ℂ => γ ⁻¹' (proj Γ '' Metric.ball p (ρ / 2)))
      (fun p => (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball).preimage γ.continuous)
      (fun x _ => by
        obtain ⟨w, hw⟩ := surj (γ x)
        exact mem_iUnion.2 ⟨w, w, Metric.mem_ball_self (by linarith), hw⟩)
    have piece : ∀ k, seg γ (t k) (t (k + 1)) - (κ (γ (t (k + 1))) - κ (γ (t k))) ∈ E ⊔ B1 := by
      intro k
      obtain ⟨p, hp⟩ := hj k
      let σ₁ : C(DeltaQ 1, ℂ ⧸ Γ) :=
        (γ.comp toI).comp (affSimp ![fromI (t k), fromI (t (k + 1))])
      have mem : ∀ u : DeltaQ 1,
          toI (affSimp ![fromI (t k), fromI (t (k + 1))] u) ∈ Icc (t k) (t (k + 1)) := by
        intro u
        have h := toI_affSimp (t k) (t (k + 1)) u
        have hab : (t k : ℝ) ≤ (t (k + 1) : ℝ) := tm k.le_succ
        have h0 := (toI u).2.1
        have h1 := (toI u).2.2
        constructor
        · show (t k : ℝ) ≤ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] u) : ℝ)
          rw [h]
          nlinarith
        · show (toI (affSimp ![fromI (t k), fromI (t (k + 1))] u) : ℝ) ≤ (t (k + 1) : ℝ)
          rw [h]
          nlinarith
      have v0 : σ₁ (fromI 0) = γ (t k) := by
        show γ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] (fromI 0))) = γ (t k)
        rw [fromI_zero, affSimp_vertexPt]
        show γ (toI (fromI (t k))) = γ (t k)
        rw [toI_fromI]
      have v1 : σ₁ (fromI 1) = γ (t (k + 1)) := by
        show γ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] (fromI 1))) = γ (t (k + 1))
        rw [fromI_one, affSimp_vertexPt]
        show γ (toI (fromI (t (k + 1)))) = γ (t (k + 1))
        rw [toI_fromI]
      obtain ⟨ζ, hσ⟩ := exists_lift Γ sep p (σ₁.comp fromI) (fun r => hp (mem (fromI r)))
      have a0 : proj Γ (ζ 0) = γ (t k) :=
        (congrArg (fun f : C(I, ℂ ⧸ Γ) => f 0) hσ).trans v0
      have a1 : proj Γ (ζ 1) = γ (t (k + 1)) :=
        (congrArg (fun f : C(I, ℂ ⧸ Γ) => f 1) hσ).trans v1
      have h := lifted ζ
      rw [hσ, a0, a1] at h
      have hseg : seg γ (t k) (t (k + 1)) = ch (σ₁.comp fromI) := one_eq_ch σ₁
      rw [hseg]
      exact h
    have total := Submodule.sum_mem (E ⊔ B1) (t := Finset.range N) fun k _ => piece k
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => κ (γ (t k)))] at total
    have sub := inB (sum_seg γ t N)
    rw [t0, tN N le_rfl, seg_zero_one] at sub
    rw [t0, tN N le_rfl] at total
    have := (E ⊔ B1).sub_mem total sub
    convert this using 1
    abel
  let H0 : (CQ (ℂ ⧸ Γ)).X 0 →ₗ[ℚ] (CQ (ℂ ⧸ Γ)).X 1 :=
    (Finsupp.linearCombination ℚ (fun p : C(DeltaQ 0, ℂ ⧸ Γ) => κ (p (vertexPt 0))) :
      (C(DeltaQ 0, ℂ ⧸ Γ) →₀ ℚ) →ₗ[ℚ] (CQ (ℂ ⧸ Γ)).X 1)
  have H0pt : ∀ x : ℂ ⧸ Γ, H0 (pt x) = κ x := fun x => by
    show Finsupp.linearCombination ℚ (fun p : C(DeltaQ 0, ℂ ⧸ Γ) => κ (p (vertexPt 0)))
      (Finsupp.single (ContinuousMap.const _ x) 1) = κ x
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have all : ∀ z : (CQ (ℂ ⧸ Γ)).X 1, z - H0 ((CQ (ℂ ⧸ Γ)).d 1 0 z) ∈ E ⊔ B1 := by
    intro z
    refine chain_induction 1 (P := fun z => z - H0 ((CQ (ℂ ⧸ Γ)).d 1 0 z) ∈ E ⊔ B1) ?_ ?_ ?_ z
    · simp
    · intro a b ha hb
      have := Submodule.add_mem _ ha hb
      rw [map_add, map_add]
      convert this using 1
      abel
    · intro σ₁ a
      have h : simplexChain σ₁ a = a • one σ₁ := simplexChain_eq_smul σ₁ a
      rw [h, map_smul, map_smul, ← smul_sub]
      refine Submodule.smul_mem _ a ?_
      rw [d_one, map_sub, H0pt, H0pt, one_eq_ch]
      exact path (σ₁.comp fromI)
  have := all z
  rwa [hz, map_zero, sub_zero] at this

end H1Torus

open H1Torus in
/-- The first rational singular homology of a complex torus has rank at most three. -/
theorem finrank_H1_torus (Γ : AddSubgroup ℂ) (w1 w2 : ℂ)
    (hω : w1.re * w2.im - w1.im * w2.re ≠ 0)
    (hΓ : ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2)
    (X : Type) [TopologicalSpace X] (e : X ≃ₜ (ℂ ⧸ Γ)) :
    Module.finrank ℚ (VFC.HQ 1 X) ≤ 3 := by
  rw [ImplicitAtlas.Full.WT.finrank_HQ_congr e]
  show Module.finrank ℚ ((CQ (ℂ ⧸ Γ)).homology 1) ≤ 3
  let E : Submodule ℚ ((CQ (ℂ ⧸ Γ)).X 1) :=
    Submodule.span ℚ (range ![ch (edge Γ 0 w1), ch (edge Γ 0 w2)])
  have : Module.Finite ℚ E := Module.Finite.span_of_finite ℚ (finite_range _)
  have hE : Module.finrank ℚ E ≤ 2 := by
    have h := finrank_range_le_card (R := ℚ) ![ch (edge Γ 0 w1), ch (edge Γ 0 w2)]
    simpa [Set.finrank] using h
  let i := ((CQ (ℂ ⧸ Γ)).iCycles 1).hom
  let π := ((CQ (ℂ ⧸ Γ)).homologyπ 1).hom
  let S : Submodule ℚ ((CQ (ℂ ⧸ Γ)).cycles 1) := E.comap i
  let j : S →ₗ[ℚ] E := LinearMap.restrict i (p := S) (q := E) fun _ h => h
  have hj : Function.Injective j := fun a b h =>
    Subtype.ext (iCycles_injective (congrArg Subtype.val h))
  have : Module.Finite ℚ S := Module.Finite.of_injective j hj
  have hS : Module.finrank ℚ S ≤ Module.finrank ℚ E :=
    LinearMap.finrank_le_finrank_of_injective hj
  have surj : Function.Surjective (π.comp S.subtype) := by
    intro y
    obtain ⟨c, hc⟩ := homologyπ_surjective (M := ℂ ⧸ Γ) y
    obtain ⟨e₀, he, b, ⟨w, hw⟩, hsum⟩ :=
      Submodule.mem_sup.1 (cycles_mem Γ w1 w2 hω hΓ _ (d_iCycles c))
    have hi : i (c - (CQ (ℂ ⧸ Γ)).toCycles 2 1 w) = e₀ := by
      have h1 : i ((CQ (ℂ ⧸ Γ)).toCycles 2 1 w) = b := (iCycles_toCycles w).trans hw
      rw [map_sub, h1]
      exact sub_eq_of_eq_add hsum.symm
    refine ⟨⟨c - (CQ (ℂ ⧸ Γ)).toCycles 2 1 w, show i _ ∈ E by rw [hi]; exact he⟩, ?_⟩
    show π (c - (CQ (ℂ ⧸ Γ)).toCycles 2 1 w) = y
    have h2 : π ((CQ (ℂ ⧸ Γ)).toCycles 2 1 w) = 0 := homologyπ_toCycles w
    rw [map_sub, h2, sub_zero]
    exact hc
  have h := LinearMap.finrank_range_le (π.comp S.subtype)
  rw [LinearMap.range_eq_top.2 surj, finrank_top] at h
  exact h.trans (hS.trans (hE.trans (by norm_num)))

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
