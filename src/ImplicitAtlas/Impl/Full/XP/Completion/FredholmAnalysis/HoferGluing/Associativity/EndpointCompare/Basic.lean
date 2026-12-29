import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftCompare
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.RightCompare

/-!
# Endpoint determinant comparison from the two-fold projection closeness estimates

Reduction of `TripleEndpointCompareStep` (`XT3_FA2_HOFER_GLUE_ASSOC_COMP`; Pardon
arXiv:1309.2370v6, §C.13.5, pp. 197–199, (C.13.22)–(C.13.24); Floer–Hofer [FH93,
Theorem 10]) to the two flat endpoint closeness estimates
`TripleEndpointClosenessLeftStep` (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_L`) and
`TripleEndpointClosenessRightStep` (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_R`).

* `floerL2NormSq_eq_l2Inner` and friends: the squared `L²` norm of a section is the
  diagonal value of the positive-definite `L²` inner product `l2Inner` on the
  fundamental strip (`HoferGluing.Preglue.Inner`), hence nonnegative, homogeneous
  of degree two, and vanishing only at `0`.
* `tripleL2Norm_smul`, `tripleL2Norm_pos`: `tripleL2Norm D` on `D.K` is homogeneous
  and positive definite.
* `det_pos_of_gauge`: pure linear algebra — if `u v : V ≃ₗ[ℝ] W` satisfy
  `νW (v x - u x) ≤ (1 / 4) * νV x` and `(1 / 2) * νV y ≤ νW (u y)` with `νV`
  positive definite and homogeneous, then `0 < det (u⁻¹ ∘ v)`: the homotopy
  `(1 - t) • id + t • (u⁻¹ ∘ v)` is injective for every `t ∈ [0, 1]`, so its
  determinant never vanishes and equals `1` at `t = 0` (intermediate value theorem on
  the determinant polynomial read in a basis).
* `proved`: instantiates `det_pos_of_gauge` at `τ = 0` and at `τ = 1`.
-/

open scoped TensorProduct Manifold ContDiff unitInterval
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare

open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue


theorem floerL2NormSq_eq_l2Inner {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (w : m.W) :
    floerL2NormSq m w = l2Inner m ⟨w, trivial⟩ ⟨w, trivial⟩ := by
  simp only [floerL2NormSq, l2Inner, LinearMap.mk₂_apply, l2InnerVal, fundStrip]

theorem floerL2NormSq_nonneg {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (w : m.W) : 0 ≤ floerL2NormSq m w := by
  rw [floerL2NormSq_eq_l2Inner]
  exact l2Inner_nonneg m ⟨w, trivial⟩

theorem floerL2NormSq_eq_zero_iff {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (w : m.W) : floerL2NormSq m w = 0 ↔ w = 0 := by
  rw [floerL2NormSq_eq_l2Inner, l2Inner_pos m]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

theorem floerL2NormSq_zero {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) : floerL2NormSq m 0 = 0 := by
  rw [floerL2NormSq_eq_l2Inner]
  have h0 : (⟨(0 : m.W), trivial⟩ : (⊤ : Submodule ℝ m.W)) = 0 := rfl
  rw [h0]
  simp

theorem floerL2NormSq_smul {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (a : ℝ) (w : m.W) :
    floerL2NormSq m (a • w) = a ^ 2 * floerL2NormSq m w := by
  rw [floerL2NormSq_eq_l2Inner, floerL2NormSq_eq_l2Inner]
  have hx : (⟨a • w, trivial⟩ : (⊤ : Submodule ℝ m.W)) = a • ⟨w, trivial⟩ := rfl
  rw [hx]
  have h1 : l2Inner m (a • (⟨w, trivial⟩ : (⊤ : Submodule ℝ m.W))) =
      a • l2Inner m ⟨w, trivial⟩ := LinearMap.map_smul (l2Inner m) a ⟨w, trivial⟩
  rw [h1, LinearMap.smul_apply, smul_eq_mul]
  have h2 : (l2Inner m ⟨w, trivial⟩) (a • (⟨w, trivial⟩ : (⊤ : Submodule ℝ m.W))) =
      a • (l2Inner m ⟨w, trivial⟩ ⟨w, trivial⟩) := LinearMap.map_smul _ a _
  rw [h2, smul_eq_mul]
  ring

theorem stabilizedL2NormSq_nonneg {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (n : ℕ) (x : Aux n × m.W) :
    0 ≤ stabilizedL2NormSq m n x := by
  unfold stabilizedL2NormSq
  have h1 : 0 ≤ ∑ i : Fin n, (x.1 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 := floerL2NormSq_nonneg m x.2
  linarith

theorem stabilizedL2NormSq_eq_zero_iff {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (n : ℕ) (x : Aux n × m.W) :
    stabilizedL2NormSq m n x = 0 ↔ x = 0 := by
  unfold stabilizedL2NormSq
  constructor
  · intro h
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (x.1 i) ^ 2 := fun i _ => sq_nonneg _
    obtain ⟨hsum, hfl⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hnn)
      (floerL2NormSq_nonneg m x.2)).mp h
    have h1 : x.1 = 0 := by
      funext i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
      exact pow_eq_zero h2
    have h2 : x.2 = 0 := (floerL2NormSq_eq_zero_iff m x.2).mp hfl
    exact Prod.ext h1 h2
  · rintro rfl
    simp [floerL2NormSq_eq_zero_iff]

theorem stabilizedL2NormSq_zero {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (n : ℕ) : stabilizedL2NormSq m n 0 = 0 := by
  simp [stabilizedL2NormSq, floerL2NormSq_zero]

theorem stabilizedL2NormSq_smul {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (n : ℕ) (a : ℝ) (x : Aux n × m.W) :
    stabilizedL2NormSq m n (a • x) = a ^ 2 * stabilizedL2NormSq m n x := by
  unfold stabilizedL2NormSq
  have hx1 : (a • x).1 = a • x.1 := rfl
  have hx2 : (a • x).2 = a • x.2 := rfl
  rw [hx1, hx2]
  have h1 : (∑ i : Fin n, ((a • x.1) i) ^ 2) = a ^ 2 * ∑ i : Fin n, (x.1 i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, floerL2NormSq_smul]
  ring

theorem tripleL2Norm_nonneg {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (x : D.K) : 0 ≤ tripleL2Norm D x :=
  Real.sqrt_nonneg _

theorem tripleL2Norm_eq_zero_iff {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (x : D.K) : tripleL2Norm D x = 0 ↔ x = 0 := by
  have hnn1 := stabilizedL2NormSq_nonneg D.m₁ D.C₁.n x.1.1
  have hnn2 := stabilizedL2NormSq_nonneg D.m₂ D.C₂.n x.2.1.1
  have hnn3 := stabilizedL2NormSq_nonneg D.m₃ D.C₃.n x.2.2.1
  have htot : 0 ≤ stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
      stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 + stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 := by
    linarith
  unfold tripleL2Norm
  rw [Real.sqrt_eq_zero htot]
  constructor
  · intro h
    have h1 : stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 = 0 := by linarith
    have h2 : stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 = 0 := by linarith
    have h3 : stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 = 0 := by linarith
    have hx1 : x.1 = 0 := Subtype.ext ((stabilizedL2NormSq_eq_zero_iff D.m₁ D.C₁.n x.1.1).mp h1)
    have hx2 : x.2.1 = 0 := Subtype.ext ((stabilizedL2NormSq_eq_zero_iff D.m₂ D.C₂.n x.2.1.1).mp h2)
    have hx3 : x.2.2 = 0 := Subtype.ext ((stabilizedL2NormSq_eq_zero_iff D.m₃ D.C₃.n x.2.2.1).mp h3)
    exact Prod.ext hx1 (Prod.ext hx2 hx3)
  · rintro rfl
    simp [stabilizedL2NormSq_zero]

theorem tripleL2Norm_pos {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (x : D.K) (hx : x ≠ 0) : 0 < tripleL2Norm D x := by
  refine lt_of_le_of_ne (tripleL2Norm_nonneg D x) (Ne.symm fun h => hx ?_)
  exact (tripleL2Norm_eq_zero_iff D x).mp h

theorem tripleL2Norm_smul {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (a : ℝ) (x : D.K) :
    tripleL2Norm D (a • x) = |a| * tripleL2Norm D x := by
  have hnn1 := stabilizedL2NormSq_nonneg D.m₁ D.C₁.n x.1.1
  have hnn2 := stabilizedL2NormSq_nonneg D.m₂ D.C₂.n x.2.1.1
  have hnn3 := stabilizedL2NormSq_nonneg D.m₃ D.C₃.n x.2.2.1
  have hs1 : stabilizedL2NormSq D.m₁ D.C₁.n (a • x).1.1 =
      a ^ 2 * stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 :=
    stabilizedL2NormSq_smul D.m₁ D.C₁.n a x.1.1
  have hs2 : stabilizedL2NormSq D.m₂ D.C₂.n (a • x).2.1.1 =
      a ^ 2 * stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 :=
    stabilizedL2NormSq_smul D.m₂ D.C₂.n a x.2.1.1
  have hs3 : stabilizedL2NormSq D.m₃ D.C₃.n (a • x).2.2.1 =
      a ^ 2 * stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 :=
    stabilizedL2NormSq_smul D.m₃ D.C₃.n a x.2.2.1
  have htot : 0 ≤ stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
      stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 + stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 := by
    linarith
  unfold tripleL2Norm
  rw [hs1, hs2, hs3]
  rw [show a ^ 2 * stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
      a ^ 2 * stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 +
      a ^ 2 * stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 =
      |a| ^ 2 * (stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 +
      stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 +
      stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1) by
    rw [sq_abs]; ring]
  rw [Real.sqrt_mul (x := |a| ^ 2) (by positivity), Real.sqrt_sq_eq_abs, abs_abs]


theorem det_pos_of_gauge {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (u v : V ≃ₗ[ℝ] W) (νV : V → ℝ) (νW : W → ℝ)
    (hνV_hom : ∀ (a : ℝ) (x : V), νV (a • x) = |a| * νV x)
    (hνV_pos : ∀ x : V, x ≠ 0 → 0 < νV x)
    (hlower : ∀ y : V, (1 / 2 : ℝ) * νV y ≤ νW (u y))
    (hclose : ∀ x : V, νW (v x - u x) ≤ (1 / 4 : ℝ) * νV x) :
    0 < LinearMap.det (u.symm.toLinearMap ∘ₗ v.toLinearMap) := by
  set Tl : V →ₗ[ℝ] V := u.symm.toLinearMap ∘ₗ v.toLinearMap with hTl
  have huTl : ∀ x : V, u (Tl x) = v x := by
    intro x
    simp [hTl]
  have hνV_zero : νV 0 = 0 := by
    have h := hνV_hom 0 (0 : V)
    simpa using h
  have hνV_nonneg : ∀ x : V, 0 ≤ νV x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, hνV_zero]
    · exact (hνV_pos x hx).le
  have hkey : ∀ x : V, νV (Tl x - x) ≤ (1 / 2 : ℝ) * νV x := by
    intro x
    have h1 : (1 / 2 : ℝ) * νV (Tl x - x) ≤ νW (u (Tl x - x)) := hlower _
    have h2 : u (Tl x - x) = v x - u x := by
      rw [map_sub, huTl x]
    rw [h2] at h1
    have h3 := hclose x
    linarith
  have hzero : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ z : V,
      ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) z = 0 → z = 0 := by
    intro t ht0 ht1 z hz
    have hz' : (1 - t) • z + t • Tl z = 0 := by simpa using hz
    by_contra hne
    have hzpos : 0 < νV z := hνV_pos z hne
    have hsum : z + t • (Tl z - z) = 0 := by
      have h2 : (1 - t) • z + t • Tl z = 0 := hz'
      rw [sub_smul, one_smul] at h2
      rw [smul_sub, ← h2]
      abel
    have hzform : z = -(t • (Tl z - z)) := by
      rw [eq_neg_iff_add_eq_zero]
      exact hsum
    have hν : νV z = t * νV (Tl z - z) := by
      conv_lhs => rw [hzform]
      rw [← neg_smul, hνV_hom, abs_neg, abs_of_nonneg ht0]
    have hle : t * νV (Tl z - z) ≤ (1 / 2 : ℝ) * νV z := by
      have hstep : t * νV (Tl z - z) ≤ 1 * νV (Tl z - z) :=
        mul_le_mul_of_nonneg_right ht1 (hνV_nonneg _)
      have hk := hkey z
      linarith
    rw [hν] at hle
    linarith
  have hinj : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Function.Injective ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) := by
    intro t ht0 ht1 x y hxy
    have hsub : ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hzero t ht0 ht1 (x - y) hsub)
  have hdet_ne : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      LinearMap.det ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) ≠ 0 := by
    intro t ht0 ht1
    have hbij : Function.Bijective ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) :=
      ⟨hinj t ht0 ht1, LinearMap.injective_iff_surjective.mp (hinj t ht0 ht1)⟩
    let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) hbij
    have hone : LinearMap.det ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) =
        LinearMap.det (e : V →ₗ[ℝ] V) := rfl
    rw [hone]
    exact (LinearEquiv.isUnit_det' e).ne_zero
  -- matrix representation
  classical
  let b : Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  let M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    LinearMap.toMatrix b b Tl
  let g : ℝ → ℝ := fun t =>
    Matrix.det ((1 - t) • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ)
      + t • M)
  have hmat : ∀ t : ℝ, LinearMap.toMatrix b b
      ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) =
      (1 - t) • (1 : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) + t • M := by
    intro t
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [M, LinearMap.toMatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        smul_eq_mul]
    · have hji : j ≠ i := fun h => hij h.symm
      simp [M, hij, hji, LinearMap.toMatrix_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, smul_eq_mul]
  have hgdet : ∀ t : ℝ, g t =
      LinearMap.det ((1 - t) • LinearMap.id + t • Tl : V →ₗ[ℝ] V) := by
    intro t
    show Matrix.det _ = _
    rw [← LinearMap.det_toMatrix b, hmat t]
  have hg0 : g 0 = 1 := by
    rw [hgdet 0]
    simp
  have hg1 : g 1 = LinearMap.det Tl := by
    rw [hgdet 1]
    simp
  have hcont : Continuous g := by
    simp only [g, Matrix.det_apply]
    fun_prop
  have hdetTl_ne : LinearMap.det Tl ≠ 0 := by
    have hbij : Function.Bijective Tl := by
      have : Tl = (v.trans u.symm).toLinearMap := by
        ext x
        simp [hTl]
      rw [this]
      exact (v.trans u.symm).bijective
    let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective Tl hbij
    have hone : LinearMap.det Tl = LinearMap.det (e : V →ₗ[ℝ] V) := rfl
    rw [hone]
    exact (LinearEquiv.isUnit_det' e).ne_zero
  by_contra hcon
  have hle : LinearMap.det Tl ≤ 0 := not_lt.mp hcon
  have hlt : LinearMap.det Tl < 0 := lt_of_le_of_ne hle hdetTl_ne
  have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
    rw [hg1, hg0]
    exact ⟨hlt.le, zero_le_one⟩
  have hrange := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) (by norm_num)
    hcont.continuousOn hmem
  obtain ⟨t, ht, hgt⟩ := hrange
  exact hdet_ne t ht.1 ht.2 (by rw [← hgdet t, hgt])



/-- `TripleEndpointCompareStep` from the two endpoint closeness estimates: the threshold is
the maximum of the two thresholds, and each endpoint determinant is handled by
`det_pos_of_gauge`. -/
theorem reduce (hcl : TripleEndpointClosenessLeftStep) (hcr : TripleEndpointClosenessRightStep) :
    TripleEndpointCompareStep := by
  intro T p q r s k δ D
  obtain ⟨ML, hML, hcl⟩ := hcl D
  obtain ⟨MR, hMR, hcr⟩ := hcr D
  refine ⟨max ML MR, le_trans hML (le_max_left ML MR), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F h1 h2 h3 h4 Ψ₀ Ψ₁ hP0 hP1 hlow0 hlow1
  have hLmax : ML ≤ max ML MR := le_max_left ML MR
  have hRmax : MR ≤ max ML MR := le_max_right ML MR
  have hc0 := hcl L₁ L₂ L'₂ L'₁ gL gR F (by linarith) (by linarith) (by linarith)
    (by linarith) Ψ₀ hP0 hlow0
  have hc1 := hcr L₁ L₂ L'₂ L'₁ gL gR F (by linarith) (by linarith) (by linarith)
    (by linarith) Ψ₁ hP1 hlow1
  haveI hK1 : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI hK2 : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI hK3 : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI hK : FiniteDimensional ℝ D.K := inferInstance
  constructor
  · haveI hKern0 : FiniteDimensional ℝ
        (stabilizedKernel (F.path 0).val (F.M 0).toLinearMap) :=
      stabilized_finite (F.path 0).val (F.M 0).toLinearMap (F.path 0).property
    refine det_pos_of_gauge hP0.equiv F.leftIteratedEquiv (tripleL2Norm D)
      (fun z : stabilizedKernel (F.path 0).val (F.M 0).toLinearMap =>
        gluedL2Norm (F.inner 0) (z : Aux D.n × F.W))
      (tripleL2Norm_smul D) (tripleL2Norm_pos D) ?_ ?_
    · intro y
      exact hlow0 y
    · intro x
      exact hc0 x
  · haveI hKern1 : FiniteDimensional ℝ
        (stabilizedKernel (F.path 1).val (F.M 1).toLinearMap) :=
      stabilized_finite (F.path 1).val (F.M 1).toLinearMap (F.path 1).property
    refine det_pos_of_gauge hP1.equiv F.rightIteratedEquiv (tripleL2Norm D)
      (fun z : stabilizedKernel (F.path 1).val (F.M 1).toLinearMap =>
        gluedL2Norm (F.inner 1) (z : Aux D.n × F.W))
      (tripleL2Norm_smul D) (tripleL2Norm_pos D) ?_ ?_
    · intro y
      exact hlow1 y
    · intro x
      exact hc1 x


/-- The reduction of `TripleEndpointCompareStep` to the two flat endpoint closeness cards. -/
theorem proved : TripleEndpointCompareStep := reduce LeftCompare.proved RightCompare.proved

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare
