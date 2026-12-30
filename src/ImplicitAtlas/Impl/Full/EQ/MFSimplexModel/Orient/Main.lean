import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ExternalNatural

/-!
The standard orientations of the simplices of `simplexFaceIndex` and the boundary formula
`∂[Δⁿ⁺¹] = Σ_j (-1)^j [∂_j Δⁿ⁺¹]` (Pardon Example 8.7.5).

The sign of a ball chart `c` of `Δⁿ` is the sign of the cone determinant
`det (x, ∂₁x, …, ∂ₙx)` of the inverse chart `x = c⁻¹(y)` on an affine piece.  This is the
standard orientation; no global chart of the simplex is needed.
-/

noncomputable section

open Set Filter Topology Metric

namespace ImplicitAtlas.Full.EQ.MFSimplex.Orient

open ImplicitAtlas.Full.EQ.MFWellPosed.Product
open ImplicitAtlas.Full.EQ.MFWellPosed.Face (cc ci cc_mem_cube ci_mem_dom cc_ci ci_cc pl_ci
  exists_open_ci insL insL_same insL_succAbove)
open ImplicitAtlas.Full.EQ.MFWellPosed.Sign (coneMap coneMap_apply det_id_add_smulRight)
open ImplicitAtlas.Full.EQ.MFChainOps (faceOr_gen orMod_gen_neg)
open Classical

/-! ### Linear algebra of cone maps -/

section Cone

variable {n N : ℕ}

/-- `h ↦ h₀ v + A (h₁, …, hₙ)` with values in an arbitrary `Euc N`. -/
def cone (v : Euc N) (A : Euc n →ₗ[ℝ] Euc N) : Euc (n + 1) →ₗ[ℝ] Euc N :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight v +
    A.comp (LinearMap.funLeft ℝ ℝ Fin.succ)

theorem cone_apply (v : Euc N) (A : Euc n →ₗ[ℝ] Euc N) (h : Euc (n + 1)) :
    cone v A h = h 0 • v + A (fun i => h i.succ) := rfl

theorem coneMap_eq_cone (v : Euc (n + 1)) (A : Euc n →ₗ[ℝ] Euc (n + 1)) :
    coneMap v A = cone v A := rfl

theorem cone_single_zero (v : Euc N) (A : Euc n →ₗ[ℝ] Euc N) :
    cone v A (fun k => if k = 0 then 1 else 0) = v := by
  have ht : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then (1 : ℝ) else 0) = 0 := by
    funext i
    simp [Fin.succ_ne_zero]
  simp only [cone_apply, if_true, one_smul, ht, map_zero, add_zero]

theorem cone_single_succ (v : Euc N) (A : Euc n →ₗ[ℝ] Euc N) (c : Fin n) :
    cone v A (fun k => if k = c.succ then 1 else 0) = A (fun k => if k = c then 1 else 0) := by
  have h0 : ((0 : Fin (n + 1)) = c.succ) = False := eq_false (Fin.succ_ne_zero c).symm
  have ht : (fun i : Fin n => if i.succ = c.succ then (1 : ℝ) else 0) =
      fun i => if i = c then 1 else 0 := by
    funext i
    simp only [Fin.succ_inj]
  simp only [cone_apply, h0, if_false, zero_smul, zero_add, ht]

/-- `h ↦ (h₀, g (h₁, …, hₙ))`. -/
def liftTail (g : Euc n →ₗ[ℝ] Euc n) : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
  LinearMap.pi (Fin.cons (α := fun _ => Euc (n + 1) →ₗ[ℝ] ℝ)
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)
    fun i => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (g.comp (LinearMap.funLeft ℝ ℝ Fin.succ)))

theorem liftTail_zero (g : Euc n →ₗ[ℝ] Euc n) (h : Euc (n + 1)) : liftTail g h 0 = h 0 := rfl

theorem liftTail_succ (g : Euc n →ₗ[ℝ] Euc n) (h : Euc (n + 1)) (i : Fin n) :
    liftTail g h i.succ = g (fun k => h k.succ) i := rfl

theorem cone_comp (v : Euc N) (B : Euc n →ₗ[ℝ] Euc N) (g : Euc n →ₗ[ℝ] Euc n) :
    cone v (B ∘ₗ g) = cone v B ∘ₗ liftTail g := by
  refine LinearMap.ext fun h => ?_
  rfl

theorem det_liftTail (g : Euc n →ₗ[ℝ] Euc n) :
    LinearMap.det (liftTail g) = LinearMap.det g := by
  have h0 : ∀ k : Fin (n + 1),
      LinearMap.toMatrix' (liftTail g) 0 k = if k = 0 then 1 else 0 := by
    intro k
    rw [LinearMap.toMatrix'_apply]
    show (if (0 : Fin (n + 1)) = k then (1 : ℝ) else 0) = _
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk.symm]
    · rw [if_neg hk, if_neg (Ne.symm hk)]
  have hsub : (LinearMap.toMatrix' (liftTail g)).submatrix Fin.succ (Fin.succAbove 0) =
      LinearMap.toMatrix' g := by
    ext a b
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, LinearMap.toMatrix'_apply,
      LinearMap.toMatrix'_apply, liftTail_succ]
    have : (fun k : Fin n => if k.succ = b.succ then (1 : ℝ) else 0) =
        fun k => if k = b then 1 else 0 := by
      funext k
      simp only [Fin.succ_inj]
    rw [this]
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix' (f := g), Matrix.det_succ_row_zero,
    Finset.sum_eq_single 0]
  · rw [h0, if_pos rfl, hsub]
    simp
  · intro k _ hk
    rw [h0, if_neg hk]
    simp
  · simp

theorem det_cone_comp (v : Euc (n + 1)) (B : Euc n →ₗ[ℝ] Euc (n + 1)) (g : Euc n →ₗ[ℝ] Euc n) :
    LinearMap.det (cone v (B ∘ₗ g)) = LinearMap.det (cone v B) * LinearMap.det g := by
  rw [cone_comp, LinearMap.det_comp, det_liftTail]

theorem det_cone_add (v : Euc (n + 1)) (M : Euc n →ₗ[ℝ] Euc (n + 1)) (w : Euc n) :
    LinearMap.det (cone (v + M w) M) = LinearMap.det (cone v M) := by
  set u : Euc (n + 1) := Fin.cons (α := fun _ => ℝ) 0 w with hu
  have e : cone (v + M w) M = cone v M ∘ₗ (LinearMap.id +
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight u) := by
    refine LinearMap.ext fun h => ?_
    have e0 : (h + h 0 • u) 0 = h 0 := by simp [hu]
    have e1 : (fun i : Fin n => (h + h 0 • u) i.succ) = (fun i => h i.succ) + h 0 • w := by
      funext i
      simp [hu]
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, cone_apply, cone_apply, e0, e1, map_add, map_smul, smul_add]
    abel
  rw [e, LinearMap.det_comp, det_id_add_smulRight]
  simp [hu]

end Cone

/-- The second column `e - F` of `cone F (cone (e - F) B)` can be replaced by `e`. -/
theorem det_cone_cone_sub {m : ℕ} (F u : Euc (m + 2)) (B : Euc m →ₗ[ℝ] Euc (m + 2)) :
    LinearMap.det (cone F (cone (u - F) B)) = LinearMap.det (cone F (cone u B)) := by
  set e₀ : Euc (m + 2) := Pi.single 0 1 with he₀
  set ψ : Euc (m + 2) →ₗ[ℝ] ℝ :=
    -(LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) 1) with hψ
  have e : cone F (cone (u - F) B) =
      cone F (cone u B) ∘ₗ (LinearMap.id + ψ.smulRight e₀) := by
    refine LinearMap.ext fun h => ?_
    set h' := ((LinearMap.id : Euc (m + 2) →ₗ[ℝ] Euc (m + 2)) + ψ.smulRight e₀) h with hh'
    have h'eq : h' = h + (-(h 1)) • e₀ := by
      rw [hh']
      rfl
    have e0 : h' 0 = h 0 - h 1 := by
      rw [h'eq]
      simp [he₀, sub_eq_add_neg]
    have e1 : (fun i : Fin (m + 1) => h' i.succ) = fun i => h i.succ := by
      funext i
      rw [h'eq]
      simp [he₀, Fin.succ_ne_zero]
    rw [LinearMap.comp_apply, ← hh', cone_apply, cone_apply (A := cone u B), e0, e1,
      cone_apply, cone_apply]
    have h1 : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = 1 := rfl
    simp only [h1, smul_sub, sub_smul]
    abel
  rw [e, LinearMap.det_comp, det_id_add_smulRight]
  have : ψ e₀ = 0 := by
    have h10 : (1 : Fin (m + 2)) ≠ 0 := one_ne_zero
    simp [hψ, he₀, h10]
  rw [this, add_zero, mul_one]

/-- Laplace expansion along the column `e_j`. -/
theorem det_cone_insert {m : ℕ} (j : Fin (m + 2)) (p : Euc (m + 1))
    (B : Euc m →ₗ[ℝ] Euc (m + 1)) :
    LinearMap.det (cone (insL j p) (cone (Pi.single j 1) (insL j ∘ₗ B))) =
      (-1) ^ ((j : ℕ) + 1) * LinearMap.det (cone p B) := by
  set K := cone (insL j p) (cone (Pi.single j 1) (insL j ∘ₗ B)) with hK
  have h1 : (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
  have hcol : ∀ i, LinearMap.toMatrix' K i 1 = if i = j then 1 else 0 := by
    intro i
    rw [LinearMap.toMatrix'_apply, hK, h1, cone_single_succ, cone_single_zero, Pi.single_apply]
  have hsub : (LinearMap.toMatrix' K).submatrix j.succAbove (Fin.succAbove 1) =
      LinearMap.toMatrix' (cone p B) := by
    ext a b
    rw [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply, hK]
    refine Fin.cases ?_ (fun c => ?_) b
    · have h2 : (1 : Fin (m + 2)).succAbove 0 = 0 := by
        rw [h1, Fin.succ_succAbove_zero]
      rw [h2, cone_single_zero, cone_single_zero, insL_succAbove]
    · have h2 : (1 : Fin (m + 2)).succAbove c.succ = c.succ.succ := by
        rw [h1, Fin.succ_succAbove_succ, Fin.succAbove_zero]
      rw [h2, cone_single_succ, cone_single_succ, cone_single_succ, LinearMap.comp_apply,
        insL_succAbove]
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix' (f := cone p B),
    Matrix.det_succ_column _ 1, Finset.sum_eq_single j]
  · rw [hcol, if_pos rfl, hsub, Fin.val_one, mul_one]
  · intro i _ hi
    rw [hcol, if_neg hi]
    simp
  · simp

/-- The cone determinant of the chart of `Δᵐ⁺¹` built on a chart of its `j`-th face. -/
theorem det_face_chart {m : ℕ} (j : Fin (m + 2)) (p : Euc (m + 1))
    (B : Euc m →ₗ[ℝ] Euc (m + 1)) (ε : ℝ) (w : Euc (m + 1)) :
    LinearMap.det (cone (insL j p + (ε • cone (Pi.single j 1 - insL j p) (insL j ∘ₗ B)) w)
        (ε • cone (Pi.single j 1 - insL j p) (insL j ∘ₗ B))) =
      ε ^ (m + 1) * ((-1) ^ ((j : ℕ) + 1) * LinearMap.det (cone p B)) := by
  rw [det_cone_add]
  have h1 : ε • cone (Pi.single j 1 - insL j p) (insL j ∘ₗ B) =
      cone (Pi.single j 1 - insL j p) (insL j ∘ₗ B) ∘ₗ (ε • LinearMap.id) := by
    rw [LinearMap.comp_smul, LinearMap.comp_id]
  have h2 : LinearMap.det (ε • LinearMap.id : Euc (m + 1) →ₗ[ℝ] Euc (m + 1)) = ε ^ (m + 1) := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
  rw [h1, det_cone_comp, h2, det_cone_cone_sub, det_cone_insert, mul_comm]

/-! ### Affine parametrisations of the simplex -/

theorem sum_insL {m : ℕ} (j : Fin (m + 1)) (w : Euc m) : ∑ i, insL j w i = ∑ i, w i := by
  rw [Fin.sum_univ_succAbove _ j, insL_same, zero_add]
  simp only [insL_succAbove]

/-- An affine parametrisation of the hyperplane `Σ xᵢ = 1` with nonzero cone determinant has an
affine inverse on the hyperplane. -/
theorem exists_retraction {d : ℕ} (Φ : Euc d →ᵃ[ℝ] Euc (d + 1)) (hsum : ∀ v, ∑ i, Φ v i = 1)
    (v₀ : Euc d) (hdet : LinearMap.det (cone (Φ v₀) Φ.linear) ≠ 0) :
    ∃ S : Euc (d + 1) →ᵃ[ℝ] Euc d, (∀ x, ∑ i, x i = 1 → Φ (S x) = x) ∧ ∀ v, S (Φ v) = v := by
  have hl : ∀ w, ∑ i, Φ.linear w i = 0 := by
    intro w
    have h := hsum (v₀ + w)
    rw [affine_add] at h
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsum v₀] at h
    linarith
  let e := (cone (Φ v₀) Φ.linear).equivOfDetNeZero hdet
  have he : ∀ h, e h = h 0 • Φ v₀ + Φ.linear (fun i => h i.succ) := fun _ => rfl
  let T : Euc (d + 1) →ₗ[ℝ] Euc d := (LinearMap.funLeft ℝ ℝ Fin.succ).comp e.symm.toLinearMap
  let S : Euc (d + 1) →ᵃ[ℝ] Euc d := T.toAffineMap + AffineMap.const ℝ _ (v₀ - T (Φ v₀))
  have hS : ∀ x, S x = v₀ + T (x - Φ v₀) := by
    intro x
    show T x + (v₀ - T (Φ v₀)) = v₀ + T (x - Φ v₀)
    rw [map_sub]
    abel
  refine ⟨S, fun x hx => ?_, fun v => ?_⟩
  · set h := e.symm (x - Φ v₀) with hh
    have heh : h 0 • Φ v₀ + Φ.linear (fun i => h i.succ) = x - Φ v₀ := by
      rw [← he, hh, e.apply_symm_apply]
    have h0 : h 0 = 0 := by
      have := congrArg (fun z : Euc (d + 1) => ∑ i, z i) heh
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hsum v₀, hl, hx] at this
      linarith
    rw [h0, zero_smul, zero_add] at heh
    have hT : T (x - Φ v₀) = fun i => h i.succ := rfl
    rw [hS, hT, affine_add, heh]
    abel
  · have h2 : e (Fin.cons (α := fun _ => ℝ) 0 (v - v₀)) = Φ v - Φ v₀ := by
      rw [he, Fin.cons_zero, zero_smul, zero_add]
      simp only [Fin.cons_succ]
      rw [affine_sub]
    have h3 : e.symm (Φ v - Φ v₀) = Fin.cons (α := fun _ => ℝ) 0 (v - v₀) := by
      rw [← h2, e.symm_apply_apply]
    have hT : T (Φ v - Φ v₀) = v - v₀ := by
      funext i
      show e.symm (Φ v - Φ v₀) i.succ = (v - v₀) i
      rw [h3, Fin.cons_succ]
    rw [hS, hT]
    abel

theorem isCompactPolyhedron_image {a b : ℕ} (Φ : Euc a →ᵃ[ℝ] Euc b) {P : Set (Euc a)}
    (hP : IsCompactPolyhedron P) : IsCompactPolyhedron (Φ '' P) := by
  have h := PL.isCompactPolyhedron_range hP (pl_affine (PL.isPLMap_val hP) Φ)
  rwa [← image_eq_range] at h

/-- The ball chart with inverse the affine map `Φ` on the cube. -/
def mkChart {d : ℕ} {A : Set (Euc (d + 1))} (Φ : Euc d →ᵃ[ℝ] Euc (d + 1))
    (S : Euc (d + 1) →ᵃ[ℝ] Euc d) (hSΦ : ∀ v, S (Φ v) = v) (hΦS : ∀ x ∈ A, Φ (S x) = x)
    (hmaps : MapsTo Φ (cube d) A) : BallChart A where
  k := d
  dom := Φ '' cube d
  dom_subset := hmaps.image_subset
  dom_ball := by
    have hdom := isCompactPolyhedron_image Φ (isCompactPolyhedron_cube d)
    refine ⟨hdom, ⟨?_⟩⟩
    exact
      { toEquiv :=
          { toFun := fun x => ⟨S x.1, by
              obtain ⟨v, hv, hx⟩ := x.2
              rw [← hx, hSΦ]
              exact hv⟩
            invFun := fun v => ⟨Φ v.1, mem_image_of_mem Φ v.2⟩
            left_inv := fun x => Subtype.ext (by
              obtain ⟨v, -, hx⟩ := x.2
              show Φ (S x.1) = x.1
              rw [← hx, hSΦ])
            right_inv := fun v => Subtype.ext (hSΦ v.1) }
        pl := pl_affine (PL.isPLMap_val hdom) S
        pl_symm := pl_affine (PL.isPLMap_val (isCompactPolyhedron_cube d)) Φ }
  exists_nhd := by
    have hv : (fun _ => (1 / 2 : ℝ)) ∈ openCube d := half_mem_openCube d
    refine ⟨Φ (fun _ => 1 / 2), hmaps (openCube_subset_cube d hv), ?_⟩
    rw [mem_nhdsWithin]
    refine ⟨S ⁻¹' openCube d, (isOpen_openCube d).preimage S.continuous_of_finiteDimensional, ?_, ?_⟩
    · rw [mem_preimage, hSΦ]
      exact hv
    · rintro x ⟨h1, h2⟩
      exact ⟨S x, openCube_subset_cube d h1, hΦS x h2⟩
  toCube :=
    have hdom := isCompactPolyhedron_image Φ (isCompactPolyhedron_cube d)
    { toEquiv :=
        { toFun := fun x => ⟨S x.1, by
            obtain ⟨v, hv, hx⟩ := x.2
            rw [← hx, hSΦ]
            exact hv⟩
          invFun := fun v => ⟨Φ v.1, mem_image_of_mem Φ v.2⟩
          left_inv := fun x => Subtype.ext (by
            obtain ⟨v, -, hx⟩ := x.2
            show Φ (S x.1) = x.1
            rw [← hx, hSΦ])
          right_inv := fun v => Subtype.ext (hSΦ v.1) }
      pl := pl_affine (PL.isPLMap_val hdom) S
      pl_symm := pl_affine (PL.isPLMap_val (isCompactPolyhedron_cube d)) Φ }

theorem mkChart_map {d : ℕ} {A : Set (Euc (d + 1))} {Φ : Euc d →ᵃ[ℝ] Euc (d + 1)}
    {S : Euc (d + 1) →ᵃ[ℝ] Euc d} {hSΦ : ∀ v, S (Φ v) = v} {hΦS : ∀ x ∈ A, Φ (S x) = x}
    {hmaps : MapsTo Φ (cube d) A} {x : Euc (d + 1)} (hx : x ∈ Φ '' cube d) :
    (mkChart Φ S hSΦ hΦS hmaps).map x = S x :=
  cmap_of_mem (mkChart Φ S hSΦ hΦS hmaps) hx

theorem mkChart_ci {d : ℕ} {A : Set (Euc (d + 1))} {Φ : Euc d →ᵃ[ℝ] Euc (d + 1)}
    {S : Euc (d + 1) →ᵃ[ℝ] Euc d} {hSΦ : ∀ v, S (Φ v) = v} {hΦS : ∀ x ∈ A, Φ (S x) = x}
    {hmaps : MapsTo Φ (cube d) A} {v : Euc d} (hv : v ∈ cube d) :
    ci (mkChart Φ S hSΦ hΦS hmaps) rfl v = Φ v := by
  show cinv (mkChart Φ S hSΦ hΦS hmaps) v = Φ v
  rw [cinv_of_mem (mkChart Φ S hSΦ hΦS hmaps) hv]
  rfl

/-! ### The sign of a chart -/

section Sign

variable {n : ℕ} {A : Set (Euc (n + 1))}

/-- `s` is the sign of the cone determinant `det (x, ∂x)` of the inverse of `c`. -/
def Good (c : BallChart A) (h : c.k = n) (s : ℤˣ) : Prop :=
  ∀ (W : Set (Euc n)) (L : Euc n →ᵃ[ℝ] Euc (n + 1)), IsOpen W → W ⊆ openCube n →
    EqOn (ci c h) L W → ∀ x ∈ W,
      LinearMap.det (cone (L x) L.linear) ≠ 0 ∧ signOf (LinearMap.det (cone (L x) L.linear)) = s

theorem exists_good (hA : ∀ x ∈ A, ∑ i, x i = 1) (c : BallChart A) (h : c.k = n) :
    ∃ s, Good c h s := by
  have hsum : ∀ y ∈ openCube n, ∑ i, ci c h y i = 1 := fun y hy =>
    hA _ (c.dom_subset (ci_mem_dom c h (openCube_subset_cube n hy)))
  obtain ⟨s, hs⟩ := ImplicitAtlas.Full.EQ.MFWellPosed.Sign.proved n (openCube n)
    (isOpen_openCube n) (convex_openCube n).isPreconnected 0 (ci c h)
    (pl_mono (openCube_subset_cube n) (pl_ci c h))
    (fun y hy h0 => by
      have := hsum y hy
      rw [h0] at this
      simp at this)
    (fun y hy y' hy' t t' ht _ he => by
      simp only [sub_zero] at he
      have h1 := congrArg (fun z : Euc (n + 1) => ∑ i, z i) he
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum y hy, hsum y' hy',
        mul_one] at h1
      rw [← h1] at he
      have h2 := smul_right_injective (Euc (n + 1)) ht.ne' he
      have h3 := congrArg (cc c h) h2
      rwa [cc_ci c h (openCube_subset_cube n hy), cc_ci c h (openCube_subset_cube n hy')] at h3)
  refine ⟨s, fun W L hW hsub heq x hx => ?_⟩
  have h := hs W L hW hsub heq x hx
  rw [sub_zero] at h
  exact h

/-- The orientation sign of a chart. -/
def sig (c : BallChart A) (h : c.k = n) : ℤˣ :=
  if he : ∃ s, Good c h s then he.choose else 1

theorem sig_good (hA : ∀ x ∈ A, ∑ i, x i = 1) (c : BallChart A) (h : c.k = n) :
    Good c h (sig c h) := by
  have he := exists_good hA c h
  unfold sig
  rw [dif_pos he]
  exact he.choose_spec

theorem exists_piece (c : BallChart A) (h : c.k = n) {W : Set (Euc n)} (hW : IsOpen W)
    (hne : W.Nonempty) (hsub : W ⊆ openCube n) :
    ∃ W' : Set (Euc n), IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ W ∧
      ∃ L : Euc n →ᵃ[ℝ] Euc (n + 1), EqOn (ci c h) L W' :=
  exists_affine_piece (pl_ci c h) hW hne (hsub.trans (openCube_subset_cube n))

theorem coherent_aux (hA : ∀ x ∈ A, ∑ i, x i = 1) (c c' : BallChart A) (hc : c.k = n)
    (hc' : c'.k = n) (z : Euc (n + 1)) (U : Set (Euc (n + 1))) (g : Euc n →ₗ[ℝ] Euc n)
    (hz : z ∈ U) (hU : U ⊆ c.dom ∩ c'.dom) (hnhd : U ∈ 𝓝[A] z)
    (hg : ∀ x ∈ U, g (cc c hc x - cc c hc z) = cc c' hc' x - cc c' hc' z) :
    sig c' hc' = sig c hc * signOf (LinearMap.det g) := by
  obtain ⟨Ω, hΩ, hzΩ, hΩU⟩ := mem_nhdsWithin.1 hnhd
  obtain ⟨W, hW, hWne, hWc, hWΩ⟩ := exists_open_ci c hc (hU hz).1 hΩ hzΩ
  set T : Euc n →ᵃ[ℝ] Euc n :=
    g.toAffineMap + AffineMap.const ℝ (Euc n) (cc c' hc' z - g (cc c hc z)) with hT
  have hTlin : T.linear = g := by
    rw [hT, AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear, add_zero]
  have hxU : ∀ y ∈ W, ci c hc y ∈ U := fun y hy =>
    hΩU ⟨hWΩ y hy, c.dom_subset (ci_mem_dom c hc (openCube_subset_cube n (hWc hy)))⟩
  have hTy : ∀ y ∈ W, T y = cc c' hc' (ci c hc y) := by
    intro y hy
    have h := hg _ (hxU y hy)
    rw [cc_ci c hc (openCube_subset_cube n (hWc hy)), map_sub] at h
    show g y + (cc c' hc' z - g (cc c hc z)) = _
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  have hTci : ∀ y ∈ W, ci c' hc' (T y) = ci c hc y := fun y hy => by
    rw [hTy y hy, ci_cc c' hc' (hU (hxU y hy)).2]
  have hTinj : InjOn T W := by
    intro y hy y' hy' h
    have h1 : ci c hc y = ci c hc y' := by rw [← hTci y hy, ← hTci y' hy', h]
    have h2 := congrArg (cc c hc) h1
    rwa [cc_ci c hc (openCube_subset_cube n (hWc hy)),
      cc_ci c hc (openCube_subset_cube n (hWc hy'))] at h2
  have hginj : Function.Injective g := by
    rw [← hTlin]
    exact linear_injective_of_injOn hW hWne hTinj
  have hgdet : LinearMap.det g ≠ 0 := by
    intro h0
    exact (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 hginj)
  set ge := LinearEquiv.ofInjectiveEndo g hginj with hge
  have hgea : ∀ u, ge u = g u := fun _ => rfl
  set V : Set (Euc n) := (fun w => ge.symm (w - (cc c' hc' z - g (cc c hc z)))) ⁻¹' W with hV
  have hVo : IsOpen V := by
    refine hW.preimage ?_
    exact ge.symm.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)
  have hTV : ∀ y ∈ W, T y ∈ V := by
    intro y hy
    show ge.symm (g y + (cc c' hc' z - g (cc c hc z)) - (cc c' hc' z - g (cc c hc z))) ∈ W
    rw [add_sub_cancel_right, ← hgea, ge.symm_apply_apply]
    exact hy
  have hVT : ∀ w ∈ V, ∃ y ∈ W, T y = w := by
    intro w hw
    refine ⟨_, hw, ?_⟩
    show g (ge.symm _) + (cc c' hc' z - g (cc c hc z)) = w
    rw [← hgea, ge.apply_symm_apply, sub_add_cancel]
  have hVc : V ⊆ openCube n := by
    refine open_subset_openCube hVo fun w hw => ?_
    obtain ⟨y, hy, rfl⟩ := hVT w hw
    rw [hTy y hy]
    exact cc_mem_cube c' hc' (hU (hxU y hy)).2
  have hVne : V.Nonempty := by
    obtain ⟨y, hy⟩ := hWne
    exact ⟨_, hTV y hy⟩
  obtain ⟨V', hV', hV'ne, hV'V, L', hL'⟩ := exists_piece c' hc' hVo hVne hVc
  set W' : Set (Euc n) := W ∩ T ⁻¹' V' with hW'
  have hW'o : IsOpen W' := hW.inter (hV'.preimage T.continuous_of_finiteDimensional)
  have hW'ne : W'.Nonempty := by
    obtain ⟨w, hw⟩ := hV'ne
    obtain ⟨y, hy, rfl⟩ := hVT w (hV'V hw)
    exact ⟨y, hy, hw⟩
  have hEq : EqOn (ci c hc) (L'.comp T) W' := by
    intro y hy
    rw [← hTci y hy.1, hL' hy.2]
    rfl
  obtain ⟨x, hx⟩ := hW'ne
  have h1 := (sig_good hA c hc W' (L'.comp T) hW'o (fun y hy => hWc hy.1) hEq x hx).2
  have h2 := sig_good hA c' hc' V' L' hV' (hV'V.trans hVc) hL' (T x) hx.2
  have h3 : LinearMap.det (cone ((L'.comp T) x) (L'.comp T).linear) =
      LinearMap.det (cone (L' (T x)) L'.linear) * LinearMap.det g := by
    have hcl : (L'.comp T).linear = L'.linear ∘ₗ T.linear := rfl
    rw [hcl, hTlin]
    exact det_cone_comp _ _ _
  rw [h3, signOf_mul h2.1 hgdet, h2.2] at h1
  rw [← h1, mul_assoc, Int.units_mul_self, mul_one]

theorem sig_coherent (hA : ∀ x ∈ A, ∑ i, x i = 1) (hk : ∀ c : BallChart A, c.k = n) :
    IsCoherentSign (fun c : BallChart A => sig c (hk c)) := by
  intro c c' h z U g hz hU hnhd hg
  show sig c' (hk c') = sig c (hk c) * signOf (LinearMap.det g)
  have hc : c.k = n := hk c
  set g₀ : Euc n →ₗ[ℝ] Euc n :=
    (castE hc).toLinearMap ∘ₗ g ∘ₗ (castE hc).symm.toLinearMap with hg₀
  have hdet : LinearMap.det g₀ = LinearMap.det g := LinearMap.det_conj g (castE hc)
  rw [← hdet]
  refine coherent_aux hA c c' (hk c) (hk c') z U g₀ hz hU hnhd fun x hx => ?_
  have h1 := congrArg (castE hc) (hg x hx)
  have e1 : (castE hc).symm (cc c (hk c) x - cc c (hk c) z) = c.map x - c.map z := by
    rw [LinearEquiv.symm_apply_eq, map_sub]
    rfl
  rw [hg₀, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe]
  rw [e1, h1, map_sub]
  rfl

/-- The standard orientation. -/
def stdOr (hA : ∀ x ∈ A, ∑ i, x i = 1) (hk : ∀ c : BallChart A, c.k = n) : Orientation A :=
  ⟨fun c => sig c (hk c), sig_coherent hA hk⟩

end Sign

/-! ### The point -/

theorem sig_point {A : Set (Euc 1)} (hA : ∀ x ∈ A, ∑ i, x i = 1) (c : BallChart A)
    (h : c.k = 0) : sig (n := 0) c h = 1 := by
  obtain ⟨W, hW, ⟨x, hx⟩, hsub, L, hL⟩ :=
    exists_piece (n := 0) c h (isOpen_openCube 0) ⟨_, half_mem_openCube 0⟩ Subset.rfl
  rw [← (sig_good hA c h W L hW hsub hL x hx).2]
  have h1 : L x 0 = 1 := by
    have hmem : ci c h x ∈ A :=
      c.dom_subset (ci_mem_dom c h (openCube_subset_cube 0 (hsub hx)))
    have := hA _ hmem
    rw [hL hx, Fin.sum_univ_one] at this
    exact this
  have hid : cone (L x) L.linear = LinearMap.id := by
    refine LinearMap.ext fun v => funext fun i => ?_
    have hi : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
    subst hi
    have ht : (fun j : Fin 0 => v j.succ) = 0 := Subsingleton.elim _ _
    rw [cone_apply, ht, map_zero, add_zero, LinearMap.id_apply, Pi.smul_apply, h1, smul_eq_mul,
      mul_one]
  rw [hid, LinearMap.det_id]
  simp [signOf]

/-! ### The faces -/

/-- Some point of an affine piece of a face chart has all barycentric coordinates positive. -/
theorem exists_pos {m : ℕ} (L : Euc m →ᵃ[ℝ] Euc (m + 1)) {W : Set (Euc m)} (hW : IsOpen W)
    (hne : W.Nonempty) (h0 : ∀ y ∈ W, ∀ i, 0 ≤ L y i)
    (hdet : ∀ y ∈ W, LinearMap.det (cone (L y) L.linear) ≠ 0) :
    ∃ y ∈ W, ∀ i, 0 < L y i := by
  have key : ∀ I : Finset (Fin (m + 1)), ∃ V : Set (Euc m), IsOpen V ∧ V.Nonempty ∧ V ⊆ W ∧
      ∀ y ∈ V, ∀ i ∈ I, 0 < L y i := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨W, hW, hne, Subset.rfl, fun _ _ i hi => absurd hi (Finset.not_mem_empty i)⟩
    | @insert i I _ ih =>
      obtain ⟨V, hV, hVne, hVW, hpos⟩ := ih
      have hex : ∃ y ∈ V, 0 < L y i := by
        by_contra hcon
        push_neg at hcon
        have hz : ∀ y ∈ V, L y i = 0 := fun y hy =>
          le_antisymm (hcon y hy) (h0 y (hVW hy) i)
        obtain ⟨y, hy⟩ := hVne
        set g : Euc m →ₗ[ℝ] Euc 1 :=
          (LinearMap.pi fun _ : Fin 1 =>
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) i).comp L.linear with hg
        have hg0 : g = 0 := by
          refine linear_eq_zero_of_open hV hy g fun w hw => funext fun _ => ?_
          show L.linear (w - y) i = 0
          rw [← affine_sub, Pi.sub_apply, hz w hw, hz y hy, sub_zero]
        have hli : ∀ v, L.linear v i = 0 := fun v => by
          have := congrFun (LinearMap.congr_fun hg0 v) 0
          exact this
        set e := (cone (L y) L.linear).equivOfDetNeZero (hdet y (hVW hy)) with he
        have h1 : cone (L y) L.linear (e.symm (Pi.single i 1)) = Pi.single i 1 :=
          e.apply_symm_apply _
        have h2 := congrFun h1 i
        rw [cone_apply, Pi.add_apply, Pi.smul_apply, hz y hy, hli, smul_zero, add_zero,
          Pi.single_eq_same] at h2
        exact zero_ne_one h2
      obtain ⟨y, hy, hyi⟩ := hex
      have hcont : Continuous fun y => L y i :=
        (continuous_apply i).comp L.continuous_of_finiteDimensional
      refine ⟨V ∩ (fun y => L y i) ⁻¹' Ioi 0, hV.inter (isOpen_Ioi.preimage hcont),
        ⟨y, hy, hyi⟩, inter_subset_left.trans hVW, fun z hz k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hz.2
      · exact hpos z hz.1 k hk
  obtain ⟨V, _, ⟨y, hy⟩, hVW, hpos⟩ := key Finset.univ
  exact ⟨y, hVW hy, fun i => hpos y hy i (Finset.mem_univ i)⟩

theorem signOf_neg_one_pow (k : ℕ) : signOf ((-1 : ℝ) ^ k) = (-1 : ℤˣ) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, signOf, if_pos one_pos]
  · rw [h.neg_one_pow, h.neg_one_pow, signOf, if_neg (by norm_num)]

theorem carrier_simplexCells (n : ℕ) :
    (simplexCells n).carrier = stdSimplex ℝ (Fin (n + 1)) :=
  Subtype.range_coe

theorem sum_carrier (n : ℕ) : ∀ x ∈ ((simplexCells n).carrier : Set (Euc (n + 1))),
    ∑ i, x i = 1 := by
  intro x hx
  rw [carrier_simplexCells] at hx
  exact hx.2

set_option maxHeartbeats 1600000 in
/-- The orientation induced on the `j`-th face differs from the standard one by `(-1)^j`. -/
theorem face_sign (m : ℕ) (j : Fin (m + 2)) (f : (simplexCells m).space → (simplexCells (m + 1)).space)
    (hf : ∀ x, (simplexCells (m + 1)).emb (f x) = insL j ((simplexCells m).emb x))
    (ε : Orientation (simplexCells (m + 1)).carrier)
    (hε : ∀ (c : BallChart ((simplexCells (m + 1)).carrier : Set (Euc (m + 2))))
      (h : c.k = m + 1), ε.sign c = sig (n := m + 1) c h)
    (ε' : Orientation (simplexCells m).carrier) (hor : IsFaceOrientation f ε ε')
    (c' : BallChart ((simplexCells m).carrier : Set (Euc (m + 1)))) (hk' : c'.k = m) :
    ε'.sign c' = (-1) ^ (j : ℕ) * sig (n := m) c' hk' := by
  obtain ⟨k, d, ds, db, en, tc⟩ := c'
  obtain rfl : k = m := hk'
  set c' : BallChart ((simplexCells k).carrier : Set (Euc (k + 1))) := ⟨k, d, ds, db, en, tc⟩
    with hc'
  have hA' := sum_carrier k
  have hA := sum_carrier (k + 1)
  have hmem' : ∀ x ∈ ((simplexCells k).carrier : Set (Euc (k + 1))),
      x ∈ stdSimplex ℝ (Fin (k + 1)) := fun x hx => by rwa [carrier_simplexCells] at hx
  -- an affine piece of the face chart
  obtain ⟨W₀, hW₀, hW₀ne, hW₀c, L, hL⟩ :=
    exists_piece (n := k) c' rfl (isOpen_openCube k) ⟨_, half_mem_openCube k⟩ Subset.rfl
  have hLmem : ∀ y ∈ W₀, L y ∈ stdSimplex ℝ (Fin (k + 1)) := fun y hy => by
    rw [← hL hy]
    exact hmem' _ (c'.dom_subset (ci_mem_dom c' rfl (openCube_subset_cube k (hW₀c hy))))
  have hdet₀ : ∀ y ∈ W₀, LinearMap.det (cone (L y) L.linear) ≠ 0 := fun y hy =>
    (sig_good hA' c' rfl W₀ L hW₀ hW₀c hL y hy).1
  have hLinj : Function.Injective L.linear := by
    refine linear_injective_of_injOn hW₀ hW₀ne fun y hy y' hy' h => ?_
    have h1 : ci c' rfl y = ci c' rfl y' := by rw [hL hy, hL hy', h]
    have h2 := congrArg (cc c' rfl) h1
    rwa [cc_ci c' rfl (openCube_subset_cube k (hW₀c hy)),
      cc_ci c' rfl (openCube_subset_cube k (hW₀c hy'))] at h2
  have hsumL : ∀ y, ∑ i, L y i = 1 := by
    obtain ⟨y₁, hy₁⟩ := hW₀ne
    set g : Euc k →ₗ[ℝ] Euc 1 := (LinearMap.pi fun _ : Fin 1 =>
      ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) i).comp L.linear with hg
    have hga : ∀ v, g v 0 = ∑ i, L.linear v i := fun v => by
      simp [hg, LinearMap.sum_apply]
    have hg0 : g = 0 := by
      refine linear_eq_zero_of_open hW₀ hy₁ g fun w hw => funext fun i => ?_
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, hga, ← affine_sub]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, (hLmem w hw).2, (hLmem y₁ hy₁).2, sub_self,
        Pi.zero_apply]
    intro y
    have h1 : ∑ i, L.linear (y - y₁) i = 0 := by
      rw [← hga, hg0]
      rfl
    rw [← affine_sub] at h1
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, (hLmem y₁ hy₁).2] at h1
    linarith
  obtain ⟨y₀, hy₀, hpos⟩ := exists_pos L hW₀ hW₀ne (fun y hy i => (hLmem y hy).1 i) hdet₀
  set p : Euc (k + 1) := L y₀ with hp
  have hsump : ∑ i, p i = 1 := hsumL y₀
  -- the neighbourhood of `y₀`
  have hO : IsOpen (W₀ ∩ ⋂ i, {y | p i / 2 < L y i}) := by
    refine hW₀.inter (isOpen_iInter_of_finite fun i => ?_)
    exact isOpen_lt continuous_const
      ((continuous_apply i).comp L.continuous_of_finiteDimensional)
  have hy₀O : y₀ ∈ W₀ ∩ ⋂ i, {y | p i / 2 < L y i} :=
    ⟨hy₀, mem_iInter.2 fun i => show p i / 2 < p i by linarith [hpos i]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO y₀ hy₀O
  set ε₀ : ℝ := min r (1 / 2) with hε₀
  have hε₀pos : 0 < ε₀ := lt_min hr (by norm_num)
  have hε₀r : ε₀ ≤ r := min_le_left _ _
  have hε₀h : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hsmall : ∀ y, dist y y₀ ≤ ε₀ / 2 → y ∈ W₀ ∧ ∀ i, p i / 2 < L y i := by
    intro y hy
    have : y ∈ ball y₀ r := by
      rw [mem_ball]
      linarith
    have h := hball this
    exact ⟨h.1, fun i => mem_iInter.1 h.2 i⟩
  -- the chart of the big simplex
  set F : Euc (k + 2) := insL j p with hF
  set M : Euc (k + 1) →ₗ[ℝ] Euc (k + 2) :=
    ε₀ • cone (Pi.single j 1 - F) (insL j ∘ₗ L.linear) with hM
  set F' : Euc (k + 2) := insL j (L (y₀ - fun _ => ε₀ / 2)) with hF'
  set Φ : Euc (k + 1) →ᵃ[ℝ] Euc (k + 2) :=
    M.toAffineMap + AffineMap.const ℝ (Euc (k + 1)) F' with hΦdef
  have hΦlin : Φ.linear = M := by
    rw [hΦdef, AffineMap.add_linear, LinearMap.toAffineMap_linear, AffineMap.const_linear,
      add_zero]
  set yv : Euc (k + 1) → Euc k := fun v => y₀ + ε₀ • fun i => v i.succ - 1 / 2 with hyv
  have hΦ : ∀ v, Φ v = insL j (L (yv v)) + (ε₀ * v 0) • (Pi.single j 1 - F) := by
    intro v
    have h1 : yv v = (y₀ - fun _ => ε₀ / 2) + ε₀ • fun i => v i.succ := by
      funext i
      simp only [hyv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    show M v + F' = _
    rw [h1, affine_add, map_add, map_smul, map_smul, hM, LinearMap.smul_apply, cone_apply,
      LinearMap.comp_apply, smul_add, smul_smul, ← hF']
    abel
  have hsumΦ : ∀ v, ∑ i, Φ v i = 1 := by
    intro v
    rw [hΦ]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hF, sum_insL, sum_insL, hsumL, hsump, Finset.sum_pi_single']
    simp
  have hyvdist : ∀ v ∈ cube (k + 1), dist (yv v) y₀ ≤ ε₀ / 2 := by
    intro v hv
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h0 : 0 ≤ v i.succ := hv.1 i.succ
    have h1 : v i.succ ≤ 1 := hv.2 i.succ
    have e : (yv v - y₀) i = ε₀ * (v i.succ - 1 / 2) := by
      simp [hyv]
    have h2 : |v i.succ - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos hε₀pos]
    exact (mul_le_mul_of_nonneg_left h2 hε₀pos.le).trans_eq (by ring)
  have hmaps : MapsTo Φ (cube (k + 1))
      ((simplexCells (k + 1)).carrier : Set (Euc (k + 2))) := by
    intro v hv
    rw [carrier_simplexCells]
    refine ⟨fun i => ?_, hsumΦ v⟩
    have h0 : 0 ≤ v 0 := hv.1 0
    have h1 : v 0 ≤ 1 := hv.2 0
    have hεv : ε₀ * v 0 ≤ 1 / 2 :=
      (mul_le_of_le_one_right hε₀pos.le h1).trans hε₀h
    have hεv0 : 0 ≤ ε₀ * v 0 := mul_nonneg hε₀pos.le h0
    have hL2 := (hsmall _ (hyvdist v hv)).2
    rw [hΦ]
    refine Fin.succAboveCases j ?_ (fun l => ?_) i
    · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hF, insL_same, insL_same,
        Pi.single_eq_same, sub_zero, zero_add, smul_eq_mul, mul_one]
      exact hεv0
    · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hF, insL_succAbove, insL_succAbove,
        Pi.single_eq_of_ne (Fin.succAbove_ne j l), zero_sub, smul_eq_mul]
      have h2 := hL2 l
      have h4 := mul_le_mul_of_nonneg_right hεv (hpos l).le
      linarith
  -- its determinant
  set v₁ : Euc (k + 1) := fun _ => 1 / 2 with hv₁
  have hΦv₁ : Φ v₁ = F + M (Fin.cons (α := fun _ => ℝ) (1 / 2) 0) := by
    have h1 : yv v₁ = y₀ := by
      funext i
      simp [hyv, hv₁]
    have h2 : M (Fin.cons (α := fun _ => ℝ) (1 / 2) 0) = (ε₀ * (1 / 2)) • (Pi.single j 1 - F) := by
      have ht : (fun i : Fin k => (Fin.cons (α := fun _ => ℝ) (1 / 2) 0 : Euc (k + 1)) i.succ) = 0 := by
        funext i
        simp
      rw [hM, LinearMap.smul_apply, cone_apply, ht, map_zero, add_zero, Fin.cons_zero, smul_smul]
    rw [hΦ, h1, h2]
  have hdetM : LinearMap.det (cone (Φ v₁) Φ.linear) =
      ε₀ ^ (k + 1) * ((-1) ^ ((j : ℕ) + 1) * LinearMap.det (cone p L.linear)) := by
    rw [hΦlin, hΦv₁, hM, hF]
    exact det_face_chart j p L.linear ε₀ _
  have hdetne : LinearMap.det (cone (Φ v₁) Φ.linear) ≠ 0 := by
    rw [hdetM]
    exact mul_ne_zero (pow_ne_zero _ hε₀pos.ne')
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hdet₀ y₀ hy₀))
  obtain ⟨S, hΦS, hSΦ⟩ := exists_retraction Φ hsumΦ v₁ hdetne
  set c : BallChart ((simplexCells (k + 1)).carrier : Set (Euc (k + 2))) :=
    mkChart Φ S hSΦ (fun x hx => hΦS x (hA x hx)) hmaps with hc
  have hsigc : sig (n := k + 1) c rfl = (-1) ^ ((j : ℕ) + 1) * sig (n := k) c' rfl := by
    have h1 := (sig_good hA c rfl (openCube (k + 1)) Φ (isOpen_openCube _) Subset.rfl
      (fun v hv => mkChart_ci (openCube_subset_cube _ hv)) v₁ (half_mem_openCube _)).2
    have h2 := (sig_good hA' c' rfl W₀ L hW₀ hW₀c hL y₀ hy₀).2
    rw [← h1, hdetM, signOf_mul (pow_ne_zero _ hε₀pos.ne')
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hdet₀ y₀ hy₀)),
      signOf_mul (pow_ne_zero _ (by norm_num)) (hdet₀ y₀ hy₀), signOf_neg_one_pow, h2]
    have h3 : signOf (ε₀ ^ (k + 1)) = 1 := if_pos (pow_pos hε₀pos _)
    rw [h3, one_mul]
  -- the face chart sits in the facet `x₀ = 0`
  obtain ⟨S', hLS', hS'L⟩ := exists_retraction L hsumL y₀ (hdet₀ y₀ hy₀)
  have hzmem : p ∈ stdSimplex ℝ (Fin (k + 1)) := hLmem y₀ hy₀
  set z : (simplexCells k).space := ⟨p, hzmem⟩ with hz
  set U : Set (simplexCells k).space :=
    (simplexCells k).emb ⁻¹' (S' ⁻¹' ball y₀ (ε₀ / 2)) with hU
  have hUo : IsOpen U :=
    (isOpen_ball.preimage S'.continuous_of_finiteDimensional).preimage continuous_induced_dom
  have hzU : z ∈ U := by
    show S' (L y₀) ∈ ball y₀ (ε₀ / 2)
    rw [hS'L]
    exact mem_ball_self (by linarith)
  have hpt : ∀ x ∈ U, ∃ y : Euc k, dist y y₀ < ε₀ / 2 ∧ (simplexCells k).emb x = L y ∧
      (simplexCells k).emb x ∈ c'.dom ∧ c'.map ((simplexCells k).emb x) = y ∧
      (simplexCells (k + 1)).emb (f x) ∈ c.dom ∧
      c.map ((simplexCells (k + 1)).emb (f x)) =
        Fin.cons (α := fun _ => ℝ) 0 (fun i => (y i - y₀ i) / ε₀ + 1 / 2) := by
    intro x hx
    set y := S' ((simplexCells k).emb x) with hy
    have hyd : dist y y₀ < ε₀ / 2 := hx
    have hxL : (simplexCells k).emb x = L y := (hLS' _ x.2.2).symm
    have hyW : y ∈ W₀ := (hsmall y hyd.le).1
    have hycube : y ∈ cube k := openCube_subset_cube k (hW₀c hyW)
    have hci : ci c' rfl y = (simplexCells k).emb x := by rw [hL hyW, hxL]
    have hdom : (simplexCells k).emb x ∈ c'.dom := hci ▸ ci_mem_dom c' rfl hycube
    have hmap : c'.map ((simplexCells k).emb x) = y := by
      rw [← hci]
      exact cc_ci c' rfl hycube
    set v : Euc (k + 1) := Fin.cons (α := fun _ => ℝ) 0 (fun i => (y i - y₀ i) / ε₀ + 1 / 2)
      with hv
    have hvcube : v ∈ cube (k + 1) := by
      have hb : ∀ i, 0 ≤ (y i - y₀ i) / ε₀ + 1 / 2 ∧ (y i - y₀ i) / ε₀ + 1 / 2 ≤ 1 := by
        intro i
        have h1 : |y i - y₀ i| ≤ ε₀ / 2 := by
          have h2 := dist_le_pi_dist y y₀ i
          rw [Real.dist_eq] at h2
          linarith
        have h3 := abs_le.1 h1
        have h4 : -(1 / 2) ≤ (y i - y₀ i) / ε₀ := by
          rw [le_div_iff₀ hε₀pos]
          linarith [h3.1]
        have h5 : (y i - y₀ i) / ε₀ ≤ 1 / 2 := by
          rw [div_le_iff₀ hε₀pos]
          linarith [h3.2]
        constructor <;> linarith
      constructor <;> intro i <;> refine Fin.cases ?_ (fun l => ?_) i
      · simp [hv]
      · simpa [hv] using (hb l).1
      · simp [hv]
      · simpa [hv] using (hb l).2
    have hyvv : yv v = y := by
      funext i
      simp only [hyv, hv, Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
      field_simp
      ring
    have hΦv : Φ v = (simplexCells (k + 1)).emb (f x) := by
      have hv0 : v 0 = 0 := rfl
      rw [hΦ, hyvv, hv0, mul_zero, zero_smul, add_zero, hf, hxL]
    have hdom2 : (simplexCells (k + 1)).emb (f x) ∈ c.dom := ⟨v, hvcube, hΦv⟩
    refine ⟨y, hyd, hxL, hdom, hmap, hdom2, ?_⟩
    have h1 : c.map ((simplexCells (k + 1)).emb (f x)) =
        S ((simplexCells (k + 1)).emb (f x)) := mkChart_map hdom2
    rw [h1, ← hΦv, hSΦ]
  set g : Euc c'.k →ₗ[ℝ] Euc c'.k := ε₀⁻¹ • LinearMap.id with hg
  have hmain := hor c c' rfl (0 : Fin (k + 1)) false z U g hzU (hUo.mem_nhds hzU)
    (fun x hx => by
      obtain ⟨y, _, _, hdom, _, hdom2, hmap2⟩ := hpt x hx
      refine ⟨hdom, hdom2, ?_⟩
      rw [hmap2]
      rfl)
    (fun x hx => by
      obtain ⟨y, _, _, _, hmap, _, hmap2⟩ := hpt x hx
      obtain ⟨y', _, hz', _, hmapz, _, hmap2z⟩ := hpt z hzU
      have hy' : y' = y₀ := by
        have h1 : L y' = L y₀ := hz'.symm
        have h2 := congrArg S' h1
        rwa [hS'L, hS'L] at h2
      have hdrop : ∀ (u : Euc k),
          dropCoord (k := c.k) (k' := c'.k) rfl (0 : Fin (k + 1))
            (Fin.cons (α := fun _ => ℝ) 0 u : Euc (k + 1)) = u := by
        intro u
        funext i
        show (Fin.cons (α := fun _ => ℝ) 0 u : Euc (k + 1)) ((0 : Fin (k + 1)).succAbove i) = u i
        rw [Fin.succAbove_zero, Fin.cons_succ]
      show g (c'.map ((simplexCells k).emb x) - c'.map ((simplexCells k).emb z)) = _
      dsimp only
      rw [hmap, hmapz, hmap2, hmap2z, hdrop, hdrop, hy']
      funext i
      simp only [hg, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      show ε₀⁻¹ * (y i - y₀ i) = ((y i - y₀ i) / ε₀ + 1 / 2) - ((y₀ i - y₀ i) / ε₀ + 1 / 2)
      rw [sub_self, zero_div]
      ring)
  have hsg : signOf (LinearMap.det g) = 1 := by
    rw [hg, LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact if_pos (pow_pos (inv_pos.2 hε₀pos) _)
  have hfs : facetSign (0 : Fin (k + 1)) false = -1 := by
    simp [facetSign]
  rw [hmain, hε c rfl, hsigc, hsg, mul_one]
  show (-1) ^ ((j : ℕ) + 1) * sig (n := k) c' rfl * facetSign (0 : Fin (k + 1)) false = _
  rw [hfs, pow_succ]
  simp
  rfl

/-! ### Assembly -/

theorem topDim_simplexCells (n : ℕ) : (simplexCells n).topDim = n := by
  show (Finset.univ : Finset (Fin (n + 1))).card - 1 = n
  simp

theorem or_ext {N : ℕ} {A : Set (Euc N)} {o o' : Orientation A} (h : ∀ c, o.sign c = o'.sign c) :
    o = o' := by
  cases o
  cases o'
  congr 1
  exact funext h

/-- The embedding of a facet of the simplex is `succAbove`, on points. -/
theorem incl_facet {m : ℕ} (e : Fin (m + 1) ↪o Fin (m + 2)) (j : Fin (m + 2))
    (he : ∀ i, e i ≠ j) (x : Euc (m + 1)) (k : Fin (m + 2)) :
    (∑ i, if e i = k then x i else 0) = insL j x k := by
  have hcard : (Finset.univ.erase j).card = m + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rfl
  have h1 := Finset.orderEmbOfFin_unique hcard (f := e)
    (fun i => Finset.mem_erase.2 ⟨he i, Finset.mem_univ _⟩) e.strictMono
  have h2 := Finset.orderEmbOfFin_unique hcard (f := j.succAbove)
    (fun i => Finset.mem_erase.2 ⟨Fin.succAbove_ne j i, Finset.mem_univ _⟩)
    (Fin.strictMono_succAbove j)
  have h3 : ∀ i, e i = j.succAbove i := fun i => by
    rw [congrFun h1 i, congrFun h2 i]
  simp only [h3]
  refine Fin.succAboveCases j ?_ (fun l => ?_) k
  · rw [insL_same]
    exact Finset.sum_eq_zero fun i _ => if_neg (Fin.succAbove_ne j i)
  · rw [insL_succAbove, Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · intro i _ hi
      exact if_neg fun h => hi (Fin.succAbove_right_injective h)
    · simp

theorem simplexStandardOrient : SimplexStandardOrient := by
  intro hv hs
  have hk : ∀ n (c : BallChart ((simplexCells n).carrier : Set (Euc (n + 1)))), c.k = n :=
    fun n c => (chart_k (hv.1 n) c).trans (topDim_simplexCells n)
  set O : ∀ n, Orientation (simplexCells n).carrier :=
    fun n => stdOr (n := n) (sum_carrier n) (hk n) with hO
  refine ⟨fun n => OrMod.gen (O n), ⟨O 0, fun c => ?_, rfl⟩, fun n s j hsj => ?_⟩
  · exact sig_point (sum_carrier 0) c (hk 0 c)
  have hcard : s.1.card - 1 = n := by
    rw [hsj, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rfl
  have key : ∀ (m : ℕ), m = n → ∀ (e : Fin (m + 1) ↪o Fin (n + 2)), (∀ i, e i ≠ j) →
      ∀ (f : (simplexCells m).space → (simplexCells (n + 1)).space),
      (∀ x k, (f x).1 k = ∑ i, if e i = k then x.1 i else 0) →
      ∀ (ε' : Orientation (simplexCells m).carrier), IsFaceOrientation f (O (n + 1)) ε' →
        OrMod.gen ε' = (-1 : ℤ) ^ (j : ℕ) • OrMod.gen (O m) := by
    intro m hm e he f hf ε' hor
    subst hm
    have hsign : ∀ c', ε'.sign c' = (-1) ^ (j : ℕ) * (O m).sign c' := by
      intro c'
      refine face_sign m j f (fun x => ?_) (O (m + 1)) (fun c h => rfl) ε' hor c' (hk m c')
      funext k
      exact (hf x k).trans (incl_facet e j he x.1 k)
    rcases Nat.even_or_odd (j : ℕ) with h | h
    · have : ε' = O m := or_ext fun c' => by rw [hsign, h.neg_one_pow, one_mul]
      rw [this, h.neg_one_pow, one_smul]
    · have : ε' = -(O m) := or_ext fun c' => by
        rw [hsign, h.neg_one_pow, neg_one_mul]
        rfl
      rw [this, h.neg_one_pow, orMod_gen_neg, neg_one_smul]
  have hdim : (simplexCells (s.1.card - 1)).topDim + 1 = (simplexCells (n + 1)).topDim := by
    rw [topDim_simplexCells, topDim_simplexCells, hcard]
  obtain ⟨ε', hε', -⟩ := ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved
    (⟨simplexFaceIndex, hv, hs⟩ : MFSet ℕ) (n + 1) s hdim (O (n + 1))
  have h1 := faceOr_gen ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved
    (⟨simplexFaceIndex, hv, hs⟩ : MFSet ℕ) (n + 1) s hdim (O (n + 1)) ε' hε'
  refine h1.trans ?_
  refine key (s.1.card - 1) hcard (simplexFaceEmb (n + 1) s) (fun i => ?_)
    (simplexFaceIndex.incl (n + 1) s) (fun x k => rfl) ε' hε'
  have hmem : simplexFaceEmb (n + 1) s i ∈ s.1 := Finset.orderEmbOfFin_mem _ _ i
  have h2 : simplexFaceEmb (n + 1) s i ∈ Finset.univ.erase j := hsj ▸ hmem
  exact (Finset.mem_erase.1 h2).1

end ImplicitAtlas.Full.EQ.MFSimplex.Orient
