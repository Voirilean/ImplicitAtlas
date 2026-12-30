import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Sign.Basic
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.SimplexCube

/-!
# Geometry, interior, and orientability of PL balls

For any PL `k`-ball `A ⊆ Euc N` with `E : PLEquiv (Subtype.val : A → Euc N) (Subtype.val : cube k → Euc k)`:
1. `plBall_isConnected`: `A` is connected.
2. `plBall_isPLManifold`: `A` is a compact PL `k`-manifold with boundary.
3. `plBall_isPLInteriorPoint_iff`: `IsPLInteriorPoint k A x ↔ (E.toEquiv ⟨x, hx⟩).1 ∈ openCube k`.
4. `plBall_nonempty_orientation`: `Nonempty (Orientation A)` via `MFWellPosed.Sign.proved`.
-/

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFWellPosed.Sign
open ImplicitAtlas.Impl.Full.MC.SameDimensionOpen

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSimplex.Cells

lemma isOpen_openCube (k : ℕ) : IsOpen (openCube k) := by
  have h : openCube k = ⋂ i : Fin k, {y : Euc k | 0 < y i ∧ y i < 1} := by ext y; simp [openCube]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

lemma openCube_subset_cube (k : ℕ) : openCube k ⊆ cube k := fun _ hy =>
  ⟨fun i => (hy i).1.le, fun i => (hy i).2.le⟩

lemma convex_openCube (k : ℕ) : Convex ℝ (openCube k) := by
  intro u hu v hv a b ha hb hab i
  change 0 < a * u i + b * v i ∧ a * u i + b * v i < 1
  rcases lt_or_eq_of_le ha with ha' | rfl
  · constructor <;> nlinarith [(hu i).1, (hu i).2, (hv i).1, (hv i).2]
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hv i

lemma openCube_nonempty (k : ℕ) : (openCube k).Nonempty :=
  ⟨fun _ => (1 / 2 : ℝ), fun _ => by norm_num⟩

lemma convex_cube (k : ℕ) : Convex ℝ (cube k) := convex_Icc 0 1

lemma cube_nonempty (k : ℕ) : (cube k).Nonempty := ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩⟩

lemma interior_cube_eq_openCube (k : ℕ) : interior (cube k) = openCube k := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
    have hsub' : ball y r ⊆ cube k := hsub.trans interior_subset
    intro i
    have hp : y + (r / 2) • (Pi.single i (1 : ℝ) : Euc k) ∈ ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), Pi.norm_single, norm_one, mul_one]; linarith
    have hm : y + (-(r / 2)) • (Pi.single i (1 : ℝ) : Euc k) ∈ ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < r / 2),
        Pi.norm_single, norm_one, mul_one]; linarith
    have h1 := (hsub' hp).2 i; have h0 := (hsub' hm).1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.one_apply, Pi.zero_apply] at h1 h0
    exact ⟨by linarith, by linarith⟩
  · exact interior_maximal (openCube_subset_cube k) (isOpen_openCube k)

lemma ball_inter_openCube_nonempty {k : ℕ} {y : Euc k} (hy : y ∈ cube k) {r : ℝ} (hr : 0 < r) :
    (ball y r ∩ openCube k).Nonempty := by
  let c : Euc k := fun _ => (1 / 2 : ℝ)
  let t : ℝ := min (1 / 2) (r / (2 * (‖c - y‖ + 1)))
  have htpos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨(1 - t) • y + t • c, ?_, fun i => ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have heq : (1 - t) • y + t • c - y = t • (c - y) := by module
    rw [heq, norm_smul, Real.norm_of_nonneg htpos.le]
    have hpos : 0 < 2 * (‖c - y‖ + 1) := by positivity
    calc t * ‖c - y‖ ≤ (r / (2 * (‖c - y‖ + 1))) * ‖c - y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < (r / (2 * (‖c - y‖ + 1))) * (‖c - y‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = r / 2 := by field_simp [hpos.ne']; ring
      _ < r := by linarith
  · change 0 < (1 - t) * y i + t * (1 / 2) ∧ (1 - t) * y i + t * (1 / 2) < 1
    have hyi0 : 0 ≤ y i := hy.1 i
    have hyi1 : y i ≤ 1 := hy.2 i
    have h1 : 0 ≤ (1 - t) * y i := mul_nonneg (by linarith) hyi0
    have h2 : (1 - t) * y i ≤ 1 - t := by nlinarith
    exact ⟨by linarith, by linarith⟩

def plEquivHomeomorph {N k : ℕ} {A : Set (Euc N)}
    (E : PLEquiv (Subtype.val : A → Euc N) (Subtype.val : cube k → Euc k)) : A ≃ₜ cube k where
  toEquiv := E.toEquiv
  continuous_toFun := Continuous.subtype_mk (IsPLMap.continuous_induced E.pl) _
  continuous_invFun := Continuous.subtype_mk (IsPLMap.continuous_induced E.pl_symm) _

lemma exists_open_affine_of_isPLMap {a b : ℕ} {U : Set (Euc a)} (hU : IsOpen U)
    (hne : U.Nonempty) {f : U → Euc b} (hpl : IsPLMap (Subtype.val : U → Euc a) f) :
    ∃ (W : Set (Euc a)) (L : Euc a →ᵃ[ℝ] Euc b) (hWU : W ⊆ U),
      IsOpen W ∧ W.Nonempty ∧ ∀ y (hy : y ∈ W), f ⟨y, hWU hy⟩ = L y := by
  obtain ⟨T, hcov, haff⟩ := hpl
  have hex : ∃ σ ∈ T, (interior (convexHull ℝ (σ : Set (Euc a)) ∩ U)).Nonempty := by
    by_contra hno; push_neg at hno
    obtain ⟨z, hzU, hzav⟩ := exists_avoid T (fun σ => convexHull ℝ (σ : Set (Euc a))) U
      (fun σ hσ => ⟨(σ.finite_toSet).isClosed_convexHull, hno σ hσ⟩) hU hne
    obtain ⟨σ, hσ, hzσ⟩ := mem_iUnion₂.1 (hcov ⟨⟨z, hzU⟩, rfl⟩)
    exact hzav σ hσ hzσ
  obtain ⟨σ, hσ, hWne⟩ := hex
  obtain ⟨L, hL⟩ := haff σ hσ
  exact ⟨interior (convexHull ℝ (σ : Set (Euc a)) ∩ U), L,
    interior_subset.trans inter_subset_right, isOpen_interior, hWne,
    fun y hy => hL ⟨y, (interior_subset hy).2⟩ (interior_subset hy).1⟩

lemma linear_injective_of_injOn_open {a b : ℕ} {W : Set (Euc a)} (hW : IsOpen W)
    (hne : W.Nonempty) {L : Euc a →ᵃ[ℝ] Euc b} (hinj : InjOn L W) :
    Function.Injective L.linear := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hW y hy
  rw [injective_iff_map_eq_zero]
  intro v hv; by_contra hv0
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hyt : y + t • v ∈ W := hsub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖v‖ = r / 2 := by simp [t]; field_simp [hnorm.ne']; ring
    linarith)
  have heq : L (y + t • v) = L y := by
    have h1 := L.map_vadd y (t • v)
    simp only [vadd_eq_add, map_smul, hv, smul_zero, zero_add] at h1
    rwa [add_comm] at h1
  have h3 : t • v = 0 := by simpa using congrArg (· - y) (hinj hyt hy heq)
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact ht.ne' h4
  · exact hv0 h4

lemma isPLMap_restrict_subset {a b : ℕ} {S T : Set (Euc a)} (hST : S ⊆ T) {f : T → Euc b}
    (hf : IsPLMap (Subtype.val : T → Euc a) f) :
    IsPLMap (Subtype.val : S → Euc a) (fun x : S => f ⟨x.1, hST x.2⟩) := by
  obtain ⟨P, hcov, haff⟩ := hf
  refine ⟨P, fun _ ⟨x, hx⟩ => hx ▸ hcov ⟨⟨x.1, hST x.2⟩, rfl⟩, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := haff σ hσ
  exact ⟨L, fun x hx => hL ⟨x.1, hST x.2⟩ hx⟩

lemma le_dim_of_isPLMap_inj {a b : ℕ} {U : Set (Euc a)} (hU : IsOpen U) (hne : U.Nonempty)
    {f : U → Euc b} (hpl : IsPLMap (Subtype.val : U → Euc a) f) (hinj : Function.Injective f) :
    a ≤ b := by
  obtain ⟨W, L, hWU, hW, hWne, hWL⟩ := exists_open_affine_of_isPLMap hU hne hpl
  have hLinj : InjOn L W := fun x hx y hy hxy =>
    congrArg Subtype.val (hinj ((hWL x hx).trans (hxy.trans (hWL y hy).symm)))
  simpa [Module.finrank_fin_fun] using
    LinearMap.finrank_le_finrank_of_injective (linear_injective_of_injOn_open hW hWne hLinj)

theorem plBall_isConnected {N k : ℕ} {A : Set (Euc N)} (hA : IsPLBall k A) : IsConnected A := by
  obtain ⟨_, ⟨E⟩⟩ := hA
  have hcube : IsConnected (cube k) := (convex_cube k).isConnected (cube_nonempty k)
  have hrange : Set.range (fun y : cube k => (E.toEquiv.symm y).1) = A := by
    ext x; exact ⟨fun ⟨y, hy⟩ => hy ▸ (E.toEquiv.symm y).2, fun hx => ⟨E.toEquiv ⟨x, hx⟩, by simp⟩⟩
  rw [← hrange]
  haveI : ConnectedSpace (cube k) :=
    { toPreconnectedSpace := isPreconnected_iff_preconnectedSpace.mp hcube.isPreconnected
      toNonempty := hcube.nonempty.to_subtype }
  exact isConnected_range (IsPLMap.continuous_induced E.pl_symm)

theorem plBall_isPLManifold {N k : ℕ} {A : Set (Euc N)} (hA : IsPLBall k A) : IsPLManifold k A :=
  ⟨hA.1, fun _ _ => ⟨A, Subset.rfl, self_mem_nhdsWithin, hA⟩⟩

theorem plBall_isPLInteriorPoint_iff {N k : ℕ} {A : Set (Euc N)} (hA : IsCompactPolyhedron A)
    (E : PLEquiv (Subtype.val : A → Euc N) (Subtype.val : cube k → Euc k))
    (x : Euc N) (hx : x ∈ A) :
    IsPLInteriorPoint k A x ↔ (E.toEquiv ⟨x, hx⟩).1 ∈ openCube k := by
  constructor
  · rintro ⟨B, hBA, -, -, hxB, F, hFx⟩
    let g : Euc k → Euc k := fun y =>
      if hy : y ∈ cube k then
        (E.toEquiv ⟨(F.toEquiv.symm ⟨y, hy⟩).1, hBA (F.toEquiv.symm ⟨y, hy⟩).2⟩).1
      else 0
    have hg_cont : ContinuousOn g (openCube k) := by
      rw [continuousOn_iff_continuous_restrict]
      have hfun : (openCube k).restrict g = fun y : openCube k =>
          (E.toEquiv ⟨(F.toEquiv.symm ⟨y.1, openCube_subset_cube k y.2⟩).1,
            hBA (F.toEquiv.symm ⟨y.1, openCube_subset_cube k y.2⟩).2⟩).1 := by
        funext y; simp [g, openCube_subset_cube k y.2]
      rw [hfun]
      exact (IsPLMap.continuous_induced E.pl).comp
        (Continuous.subtype_mk
          ((IsPLMap.continuous_induced F.pl_symm).comp (Continuous.subtype_mk continuous_subtype_val _)) _)
    have hg_inj : InjOn g (openCube k) := by
      intro y₁ hy₁ y₂ hy₂ hEq
      simp only [g, dif_pos (openCube_subset_cube k hy₁), dif_pos (openCube_subset_cube k hy₂)] at hEq
      have h1 := E.toEquiv.injective (Subtype.ext hEq)
      have h1' : (F.toEquiv.symm ⟨y₁, openCube_subset_cube k hy₁⟩).1 =
          (F.toEquiv.symm ⟨y₂, openCube_subset_cube k hy₂⟩).1 :=
        congrArg (Subtype.val : A → Euc N) h1
      have h2 := F.toEquiv.symm.injective (Subtype.ext h1')
      exact congrArg (Subtype.val : cube k → Euc k) h2
    have hopen : IsOpen (g '' openCube k) :=
      isOpen_image_of_injOn (isOpen_openCube k) g hg_cont hg_inj
    have hsub : g '' openCube k ⊆ cube k := by
      rintro _ ⟨y, hy, rfl⟩
      simp only [g, dif_pos (openCube_subset_cube k hy)]
      exact (E.toEquiv _).2
    have hmem : (E.toEquiv ⟨x, hx⟩).1 ∈ g '' openCube k := by
      refine ⟨(F.toEquiv ⟨x, hxB⟩).1, hFx, ?_⟩
      simp only [g, dif_pos (F.toEquiv ⟨x, hxB⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
    rw [← interior_cube_eq_openCube]
    exact interior_maximal hsub hopen hmem
  · exact fun hopen => ⟨A, Subset.rfl, self_mem_nhdsWithin, ⟨hA, ⟨E⟩⟩, hx, E, hopen⟩

/-! ### Orientability of PL balls via `MFWellPosed.Sign.proved` -/

private lemma ballChart_dim_eq {N k : ℕ} {A : Set (Euc N)}
    (E : PLEquiv (Subtype.val : A → Euc N) (Subtype.val : cube k → Euc k))
    (c : BallChart A) : c.k = k := by
  apply le_antisymm
  · let f : openCube c.k → Euc k := fun y =>
      (E.toEquiv ⟨(c.toCube.toEquiv.symm ⟨y.1, openCube_subset_cube c.k y.2⟩).1,
        c.dom_subset (c.toCube.toEquiv.symm _).2⟩).1
    have hf_pl : IsPLMap (Subtype.val : openCube c.k → Euc c.k) f :=
      isPLMap_restrict_subset (openCube_subset_cube c.k)
        (IsPLMap.comp (h := fun y : cube c.k => (⟨(c.toCube.toEquiv.symm y).1,
          c.dom_subset (c.toCube.toEquiv.symm y).2⟩ : A)) c.toCube.pl_symm E.pl)
    have hf_inj : Function.Injective f := fun y₁ y₂ hEq => by
      have h1 := E.toEquiv.injective (Subtype.ext hEq)
      have h1' : (c.toCube.toEquiv.symm ⟨y₁.1, openCube_subset_cube c.k y₁.2⟩).1 =
          (c.toCube.toEquiv.symm ⟨y₂.1, openCube_subset_cube c.k y₂.2⟩).1 :=
        congrArg (Subtype.val : A → Euc N) h1
      have h2 := c.toCube.toEquiv.symm.injective (Subtype.ext h1')
      exact Subtype.ext (congrArg (Subtype.val : cube c.k → Euc c.k) h2)
    exact le_dim_of_isPLMap_inj (isOpen_openCube c.k) (openCube_nonempty c.k) hf_pl hf_inj
  · obtain ⟨x, hxA, hnhd⟩ := c.exists_nhd
    have hnhdA : {a : A | a.1 ∈ c.dom} ∈ 𝓝 (⟨x, hxA⟩ : A) := by
      rw [nhds_induced]
      obtain ⟨t, ht, hxt, hsub⟩ := mem_nhdsWithin.1 hnhd
      exact ⟨t, ht.mem_nhds hxt, fun a ha => hsub ⟨ha, a.2⟩⟩
    have hnhdC : (plEquivHomeomorph E) '' {a : A | a.1 ∈ c.dom} ∈ 𝓝 (E.toEquiv ⟨x, hxA⟩) := by
      change (plEquivHomeomorph E) '' {a : A | a.1 ∈ c.dom} ∈ 𝓝 ((plEquivHomeomorph E) ⟨x, hxA⟩)
      rw [← (plEquivHomeomorph E).map_nhds_eq ⟨x, hxA⟩]
      exact Filter.image_mem_map hnhdA
    rw [Metric.mem_nhds_iff] at hnhdC
    obtain ⟨r, hr, hball⟩ := hnhdC
    let O : Set (Euc k) := ball (E.toEquiv ⟨x, hxA⟩).1 r ∩ openCube k
    have hO_sub : ∀ y (hy : y ∈ O), (E.toEquiv.symm ⟨y, openCube_subset_cube k hy.2⟩).1 ∈ c.dom := by
      intro y hy
      have hyb : (⟨y, openCube_subset_cube k hy.2⟩ : cube k) ∈ Metric.ball (E.toEquiv ⟨x, hxA⟩) r := hy.1
      obtain ⟨a, ha, haeq⟩ := hball hyb
      have : E.toEquiv.symm ⟨y, openCube_subset_cube k hy.2⟩ = a := by
        rw [← haeq]; exact (E.toEquiv.symm_apply_apply a)
      rwa [this]
    let g : O → Euc c.k := fun y =>
      (c.toCube.toEquiv ⟨(E.toEquiv.symm ⟨y.1, openCube_subset_cube k y.2.2⟩).1,
        hO_sub y.1 y.2⟩).1
    have hg_pl : IsPLMap (Subtype.val : O → Euc k) g :=
      IsPLMap.comp
        (h := fun y : O => (⟨(E.toEquiv.symm ⟨y.1, openCube_subset_cube k y.2.2⟩).1,
          hO_sub y.1 y.2⟩ : c.dom))
        (isPLMap_restrict_subset (inter_subset_right.trans (openCube_subset_cube k)) E.pl_symm)
        c.toCube.pl
    have hg_inj : Function.Injective g := fun y₁ y₂ hEq => by
      have h1 := c.toCube.toEquiv.injective (Subtype.ext hEq)
      have h1' : (E.toEquiv.symm ⟨y₁.1, openCube_subset_cube k y₁.2.2⟩).1 =
          (E.toEquiv.symm ⟨y₂.1, openCube_subset_cube k y₂.2.2⟩).1 :=
        congrArg (Subtype.val : c.dom → Euc N) h1
      have h2 := E.toEquiv.symm.injective (Subtype.ext h1')
      exact Subtype.ext (congrArg (Subtype.val : cube k → Euc k) h2)
    exact le_dim_of_isPLMap_inj (isOpen_ball.inter (isOpen_openCube k))
      (ball_inter_openCube_nonempty (E.toEquiv ⟨x, hxA⟩).2 hr) hg_pl hg_inj

private def consOneAff (k : ℕ) : Euc k →ᵃ[ℝ] Euc (k + 1) where
  toFun y := Fin.cons 1 y
  linear :=
    { toFun := fun v => Fin.cons 0 v
      map_add' := fun u v => by funext i; refine Fin.cases (by simp) (fun _ => rfl) i
      map_smul' := fun c u => by funext i; refine Fin.cases (by simp) (fun _ => rfl) i }
  map_vadd' := fun p v => by
    funext i; refine Fin.cases (by simp [vadd_eq_add]) (fun _ => by simp [vadd_eq_add, add_comm]) i

private lemma det_coneMap_consOne {k : ℕ} (L : Euc k →ᵃ[ℝ] Euc k) (x : Euc k) :
    LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).smulRight
        ((consOneAff k).comp L x - 0) +
      ((consOneAff k).comp L).linear.comp (LinearMap.funLeft ℝ ℝ Fin.succ)) =
    LinearMap.det L.linear := by
  let M := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).smulRight
      ((consOneAff k).comp L x - 0) +
    ((consOneAff k).comp L).linear.comp (LinearMap.funLeft ℝ ℝ Fin.succ)
  have hcol0 : ∀ v : Euc k, ((consOneAff k).comp L).linear v 0 = 0 := fun _ => rfl
  have hcolS : ∀ (v : Euc k) (i : Fin k), ((consOneAff k).comp L).linear v i.succ = L.linear v i :=
    fun _ _ => rfl
  rw [← LinearMap.det_toMatrix', ← LinearMap.det_toMatrix', Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · have h00 : LinearMap.toMatrix' M 0 0 = 1 := by
      rw [LinearMap.toMatrix'_apply]
      simp only [M, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        LinearMap.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, hcol0, add_zero]
      simp [consOneAff]
    have hsub : (LinearMap.toMatrix' M).submatrix Fin.succ Fin.succ = LinearMap.toMatrix' L.linear := by
      ext i j
      simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, M, LinearMap.add_apply,
        LinearMap.smulRight_apply, LinearMap.proj_apply, LinearMap.comp_apply,
        LinearMap.funLeft_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, hcolS]
      rw [if_neg (Fin.succ_ne_zero j).symm, zero_mul, zero_add]
      have hvec : (LinearMap.funLeft ℝ ℝ Fin.succ)
          (fun j' : Fin (k + 1) => if j' = j.succ then (1 : ℝ) else 0) =
          (fun j' : Fin k => if j' = j then (1 : ℝ) else 0) := by
        funext r; simp [LinearMap.funLeft_apply, Fin.succ_inj]
      rw [hvec]
    change (-1 : ℝ) ^ (0 : ℕ) * LinearMap.toMatrix' M 0 0 *
      ((LinearMap.toMatrix' M).submatrix Fin.succ (0 : Fin (k + 1)).succAbove).det =
      (LinearMap.toMatrix' L.linear).det
    rw [h00, Fin.succAbove_zero, hsub]; simp
  · intro j _ hj
    have h0j : LinearMap.toMatrix' M 0 j = 0 := by
      rw [LinearMap.toMatrix'_apply]
      simp [M, hcol0, hj.symm]
    change (-1 : ℝ) ^ (j : ℕ) * LinearMap.toMatrix' M 0 j * _ = 0
    rw [h0j]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

private def castVec_linearEquiv {a b : ℕ} (h : a = b) : Euc a ≃ₗ[ℝ] Euc b where
  toFun := castVec h
  invFun := castVec h.symm
  left_inv v := by funext i; simp [castVec]
  right_inv v := by funext i; simp [castVec]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma det_conj_castVec {a b : ℕ} (h : a = b) (g : Euc a →ₗ[ℝ] Euc a) :
    LinearMap.det ((castVec_linearEquiv h).toLinearMap.comp
      (g.comp (castVec_linearEquiv h).symm.toLinearMap)) = LinearMap.det g := by
  subst h
  have : (castVec_linearEquiv (a := a) rfl).toLinearMap = LinearMap.id := by
    ext v i; rfl
  have h2 : (castVec_linearEquiv (a := a) rfl).symm.toLinearMap = LinearMap.id := by
    ext v i; rfl
  rw [this, h2, LinearMap.comp_id, LinearMap.id_comp]

private lemma signOf_mul_ne_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signOf (a * b) = signOf a * signOf b := by
  unfold signOf
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · rw [if_neg (not_lt.mpr ha'.le), if_neg (not_lt.mpr hb'.le), if_pos (mul_pos_of_neg_of_neg ha' hb')]
    decide
  · rw [if_neg (not_lt.mpr ha'.le), if_pos hb', if_neg (not_lt.mpr (mul_neg_of_neg_of_pos ha' hb').le)]
    decide
  · rw [if_pos ha', if_neg (not_lt.mpr hb'.le), if_neg (not_lt.mpr (mul_neg_of_pos_of_neg ha' hb').le)]
    decide
  · rw [if_pos ha', if_pos hb', if_pos (mul_pos ha' hb')]
    decide

theorem plBall_nonempty_orientation {N k : ℕ} {A : Set (Euc N)}
    (E : PLEquiv (Subtype.val : A → Euc N) (Subtype.val : cube k → Euc k)) :
    Nonempty (Orientation A) := by
  let transMap (c : BallChart A) : Euc k → Euc k := fun y =>
    if hy : y ∈ cube k then
      let hc := ballChart_dim_eq E c
      (E.toEquiv ⟨(c.toCube.toEquiv.symm ⟨castVec hc.symm y,
        ⟨fun i => hy.1 _, fun i => hy.2 _⟩⟩).1,
        c.dom_subset (c.toCube.toEquiv.symm _).2⟩).1
    else 0
  have hsign : ∀ c : BallChart A, ∃ s : ℤˣ, ∀ (W : Set (Euc k)) (L : Euc k →ᵃ[ℝ] Euc k),
      IsOpen W → W ⊆ openCube k → EqOn (transMap c) L W → ∀ x ∈ W,
        LinearMap.det L.linear ≠ 0 ∧ signOf (LinearMap.det L.linear) = s := by
    intro c
    have hc : c.k = k := ballChart_dim_eq E c
    let f : Euc k → Euc (k + 1) := fun y => consOneAff k (transMap c y)
    have hf_pl : IsPLMap (Subtype.val : openCube k → Euc k) (fun y : openCube k => f y.1) := by
      have hcast : IsPLMap (Subtype.val : openCube k → Euc k)
          (fun y : openCube k => (⟨castVec hc.symm y.1,
            ⟨fun i => (openCube_subset_cube k y.2).1 _,
             fun i => (openCube_subset_cube k y.2).2 _⟩⟩ : cube c.k).1) := by
        refine ⟨Finset.univ.image (cubeVerts (k := k)), ?_,
          fun _ _ => ⟨(castVec_linearEquiv hc.symm).toAffineMap, fun _ _ => rfl⟩⟩
        rintro _ ⟨y, rfl⟩
        simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨cubeVerts (Tuple.sort y.1), ⟨Tuple.sort y.1, rfl⟩,
          by rw [← ordCube_eq_convexHull]; exact ⟨openCube_subset_cube k y.2, Tuple.monotone_sort y.1⟩⟩
      have htrans : IsPLMap (Subtype.val : openCube k → Euc k)
          (fun y : openCube k => transMap c y.1) := by
        have hcomp := IsPLMap.comp
          (h := fun y : openCube k => (⟨castVec hc.symm y.1,
            ⟨fun i => (openCube_subset_cube k y.2).1 _,
             fun i => (openCube_subset_cube k y.2).2 _⟩⟩ : cube c.k))
          hcast
          (IsPLMap.comp (h := fun z : cube c.k => (⟨(c.toCube.toEquiv.symm z).1,
            c.dom_subset (c.toCube.toEquiv.symm z).2⟩ : A)) c.toCube.pl_symm E.pl)
        have heq : (fun y : openCube k => transMap c y.1) =
            fun y : openCube k => (E.toEquiv ⟨(c.toCube.toEquiv.symm ⟨castVec hc.symm y.1,
              ⟨fun i => (openCube_subset_cube k y.2).1 _,
               fun i => (openCube_subset_cube k y.2).2 _⟩⟩).1,
              c.dom_subset (c.toCube.toEquiv.symm _).2⟩).1 := by
          funext y; simp [transMap, dif_pos (openCube_subset_cube k y.2)]
        rwa [heq]
      obtain ⟨T, hcov, haff⟩ := htrans
      exact ⟨T, hcov, fun σ hσ => by
        obtain ⟨L, hL⟩ := haff σ hσ
        exact ⟨(consOneAff k).comp L, fun y hy => congrArg (consOneAff k) (hL y hy)⟩⟩
    have hf_ne : ∀ y ∈ openCube k, f y ≠ 0 := fun y _ h0 =>
      one_ne_zero (congrFun h0 0)
    have hf_inj : ∀ y ∈ openCube k, ∀ y' ∈ openCube k, ∀ t t' : ℝ, 0 < t → 0 < t' →
        t • (f y - 0) = t' • (f y' - 0) → y = y' := by
      intro y hy y' hy' t t' ht _ hEq
      have ht_eq : t = t' := by
        have h0 := congrFun hEq 0
        simpa [f, consOneAff] using h0
      subst ht_eq
      have hfy : f y = f y' := by
        have := smul_right_injective (Euc (k + 1)) ht.ne' hEq
        simpa using this
      have htr : transMap c y = transMap c y' := by
        funext i; simpa [f, consOneAff] using congrFun hfy i.succ
      simp only [transMap, dif_pos (openCube_subset_cube k hy),
        dif_pos (openCube_subset_cube k hy')] at htr
      have h1 := E.toEquiv.injective (Subtype.ext htr)
      have h1' : (c.toCube.toEquiv.symm ⟨castVec hc.symm y,
            ⟨fun i => (openCube_subset_cube k hy).1 _, fun i => (openCube_subset_cube k hy).2 _⟩⟩).1 =
          (c.toCube.toEquiv.symm ⟨castVec hc.symm y',
            ⟨fun i => (openCube_subset_cube k hy').1 _, fun i => (openCube_subset_cube k hy').2 _⟩⟩).1 :=
        congrArg (Subtype.val : A → Euc N) h1
      have h2 := c.toCube.toEquiv.symm.injective (Subtype.ext h1')
      funext i
      have h3 := congrFun (congrArg (Subtype.val : cube c.k → Euc c.k) h2) (Fin.cast hc.symm i)
      simpa [castVec] using h3
    obtain ⟨s, hs⟩ := MFWellPosed.Sign.proved k (openCube k) (isOpen_openCube k)
      (convex_openCube k).isPreconnected 0 f hf_pl hf_ne hf_inj
    refine ⟨s, fun W L hW hWU hWL x hx => ?_⟩
    have hspec := hs W ((consOneAff k).comp L) hW hWU
      (fun y hy => congrArg (consOneAff k) (hWL hy)) x hx
    rwa [det_coneMap_consOne L x] at hspec
  choose ε hε using hsign
  refine ⟨⟨ε, ?_⟩⟩
  intro c c' h z U g hz hU hnhd hg
  have hc : c.k = k := ballChart_dim_eq E c
  have hc' : c'.k = k := ballChart_dim_eq E c'
  have hnhdC : (plEquivHomeomorph c.toCube) '' {a : c.dom | a.1 ∈ U} ∈
      𝓝 (c.toCube.toEquiv ⟨z, (hU hz).1⟩) := by
    change (plEquivHomeomorph c.toCube) '' {a : c.dom | a.1 ∈ U} ∈
      𝓝 ((plEquivHomeomorph c.toCube) ⟨z, (hU hz).1⟩)
    rw [← (plEquivHomeomorph c.toCube).map_nhds_eq ⟨z, (hU hz).1⟩]
    refine Filter.image_mem_map ?_
    rw [nhds_induced]
    obtain ⟨t, ht, hzt, hsub⟩ := mem_nhdsWithin.1 hnhd
    exact ⟨t, ht.mem_nhds hzt, fun a ha => hsub ⟨ha, c.dom_subset a.2⟩⟩
  rw [Metric.mem_nhds_iff] at hnhdC
  obtain ⟨r, hr, hball⟩ := hnhdC
  let y₀ : Euc k := castVec hc (c.map z)
  let y'₀ : Euc k := castVec hc' (c'.map z)
  have hy₀ : y₀ ∈ cube k := by
    have hz1 : z ∈ c.dom := (hU hz).1
    have hmem : c.map z ∈ cube c.k := by simp [BallChart.map, dif_pos hz1]
    exact ⟨fun i => hmem.1 _, fun i => hmem.2 _⟩
  let O₀ : Set (Euc k) := ball y₀ r ∩ openCube k
  have hO₀_open : IsOpen O₀ := isOpen_ball.inter (isOpen_openCube k)
  have hO₀_ne : O₀.Nonempty := ball_inter_openCube_nonempty hy₀ hr
  have hO₀_inU : ∀ y (hy : y ∈ O₀), (c.toCube.toEquiv.symm ⟨castVec hc.symm y,
      ⟨fun i => (openCube_subset_cube k hy.2).1 _,
       fun i => (openCube_subset_cube k hy.2).2 _⟩⟩).1 ∈ U := by
    intro y hy
    have hdist : dist (⟨castVec hc.symm y, ⟨fun i => (openCube_subset_cube k hy.2).1 _,
        fun i => (openCube_subset_cube k hy.2).2 _⟩⟩ : cube c.k)
        (c.toCube.toEquiv ⟨z, (hU hz).1⟩) < r := by
      have h1 : dist y y₀ < r := hy.1
      rw [Subtype.dist_eq, dist_pi_lt_iff hr]
      rw [dist_pi_lt_iff hr] at h1
      intro i
      have hci := h1 (Fin.cast hc i)
      simpa [y₀, castVec, BallChart.map, dif_pos (hU hz).1] using hci
    obtain ⟨a, ha, haeq⟩ := hball hdist
    have : c.toCube.toEquiv.symm ⟨castVec hc.symm y,
        ⟨fun i => (openCube_subset_cube k hy.2).1 _,
         fun i => (openCube_subset_cube k hy.2).2 _⟩⟩ = a := by
      rw [← haeq]; exact c.toCube.toEquiv.symm_apply_apply a
    rwa [this]
  let g_k : Euc k →ₗ[ℝ] Euc k :=
    (castVec_linearEquiv hc).toLinearMap.comp (g.comp (castVec_linearEquiv hc).symm.toLinearMap)
  let Taff : Euc k →ᵃ[ℝ] Euc k :=
    { toFun := fun y => g_k (y - y₀) + y'₀
      linear := g_k
      map_vadd' := fun p v => by simp [vadd_eq_add, add_sub_assoc, map_add]; abel }
  have hT_eq : ∀ y (hy : y ∈ O₀),
      Taff y = castVec hc' (c'.map (c.toCube.toEquiv.symm ⟨castVec hc.symm y,
        ⟨fun i => (openCube_subset_cube k hy.2).1 _,
         fun i => (openCube_subset_cube k hy.2).2 _⟩⟩).1) := by
    intro y hy
    set x := (c.toCube.toEquiv.symm ⟨castVec hc.symm y,
      ⟨fun i => (openCube_subset_cube k hy.2).1 _,
       fun i => (openCube_subset_cube k hy.2).2 _⟩⟩).1
    have hxU : x ∈ U := hO₀_inU y hy
    have hcx : c.map x = castVec hc.symm y := by
      simp [BallChart.map, dif_pos (hU hxU).1, x]
    have hgx := hg x hxU
    funext i
    have hval := congrFun hgx (Fin.cast hc.symm i)
    have hsub : castVec hc.symm (y - y₀) = c.map x - c.map z := by
      funext j; simp [castVec, y₀, hcx]
    have hlhs : g_k (y - y₀) i = g (c.map x - c.map z) (Fin.cast hc.symm i) := by
      change g (castVec hc.symm (y - y₀)) (Fin.cast hc.symm i) = _
      rw [hsub]
    change g_k (y - y₀) i + y'₀ i = _
    rw [hlhs, hval]
    simp [y'₀, castVec]
  have hT_inj : InjOn Taff O₀ := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rw [hT_eq y₁ hy₁, hT_eq y₂ hy₂] at hEq
    have hx₁ := hO₀_inU y₁ hy₁; have hx₂ := hO₀_inU y₂ hy₂
    have hEq' : c'.map (c.toCube.toEquiv.symm ⟨castVec hc.symm y₁,
          ⟨fun i => (openCube_subset_cube k hy₁.2).1 _, fun i => (openCube_subset_cube k hy₁.2).2 _⟩⟩).1 =
        c'.map (c.toCube.toEquiv.symm ⟨castVec hc.symm y₂,
          ⟨fun i => (openCube_subset_cube k hy₂.2).1 _, fun i => (openCube_subset_cube k hy₂.2).2 _⟩⟩).1 := by
      funext j; simpa [castVec] using congrFun hEq (Fin.cast hc' j)
    simp only [BallChart.map, dif_pos (hU hx₁).2, dif_pos (hU hx₂).2] at hEq'
    have h1 := c'.toCube.toEquiv.injective (Subtype.ext hEq')
    have h1' : (c.toCube.toEquiv.symm ⟨castVec hc.symm y₁,
          ⟨fun i => (openCube_subset_cube k hy₁.2).1 _, fun i => (openCube_subset_cube k hy₁.2).2 _⟩⟩).1 =
        (c.toCube.toEquiv.symm ⟨castVec hc.symm y₂,
          ⟨fun i => (openCube_subset_cube k hy₂.2).1 _, fun i => (openCube_subset_cube k hy₂.2).2 _⟩⟩).1 :=
      congrArg (Subtype.val : c'.dom → Euc N) h1
    have h2 := c.toCube.toEquiv.symm.injective (Subtype.ext h1')
    funext i; simpa [castVec] using congrFun (congrArg (Subtype.val : cube c.k → Euc c.k) h2) (Fin.cast hc.symm i)
  have hgk_inj : Function.Injective g_k := linear_injective_of_injOn_open hO₀_open hO₀_ne hT_inj
  have hgk_bij : Function.Bijective g_k := ⟨hgk_inj, LinearMap.injective_iff_surjective.mp hgk_inj⟩
  let g_equiv : Euc k ≃L[ℝ] Euc k := (LinearEquiv.ofBijective g_k hgk_bij).toContinuousLinearEquiv
  have hT_open : IsOpen (Taff '' O₀) := by
    let hHomeo : Euc k ≃ₜ Euc k :=
      (Homeomorph.subRight y₀).trans (g_equiv.toHomeomorph.trans (Homeomorph.addRight y'₀))
    have heq : Taff '' O₀ = hHomeo '' O₀ := by ext y; simp [Taff, hHomeo, g_equiv]
    rw [heq]; exact hHomeo.isOpenMap O₀ hO₀_open
  have hT_sub : Taff '' O₀ ⊆ openCube k := by
    rw [← interior_cube_eq_openCube]
    refine interior_maximal ?_ hT_open
    rintro _ ⟨y, hy, rfl⟩
    rw [hT_eq y hy]
    have hxU := hO₀_inU y hy
    have hmem : c'.map (c.toCube.toEquiv.symm ⟨castVec hc.symm y,
        ⟨fun i => (openCube_subset_cube k hy.2).1 _, fun i => (openCube_subset_cube k hy.2).2 _⟩⟩).1 ∈ cube c'.k := by
      simp [BallChart.map, dif_pos (hU hxU).2]
    exact ⟨fun i => hmem.1 _, fun i => hmem.2 _⟩
  have htrans'_pl : IsPLMap (Subtype.val : (Taff '' O₀) → Euc k)
      (fun y : Taff '' O₀ => transMap c' y.1) := by
    have hcast : IsPLMap (Subtype.val : (Taff '' O₀) → Euc k)
        (fun y : Taff '' O₀ => (⟨castVec hc'.symm y.1,
          ⟨fun i => (openCube_subset_cube k (hT_sub y.2)).1 _,
           fun i => (openCube_subset_cube k (hT_sub y.2)).2 _⟩⟩ : cube c'.k).1) := by
      refine ⟨Finset.univ.image (cubeVerts (k := k)), ?_,
        fun _ _ => ⟨(castVec_linearEquiv hc'.symm).toAffineMap, fun _ _ => rfl⟩⟩
      rintro _ ⟨y, rfl⟩
      simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨cubeVerts (Tuple.sort y.1), ⟨Tuple.sort y.1, rfl⟩,
        by rw [← ordCube_eq_convexHull]; exact ⟨openCube_subset_cube k (hT_sub y.2), Tuple.monotone_sort y.1⟩⟩
    have hcomp := IsPLMap.comp
      (h := fun y : Taff '' O₀ => (⟨castVec hc'.symm y.1,
        ⟨fun i => (openCube_subset_cube k (hT_sub y.2)).1 _,
         fun i => (openCube_subset_cube k (hT_sub y.2)).2 _⟩⟩ : cube c'.k))
      hcast
      (IsPLMap.comp (h := fun w : cube c'.k => (⟨(c'.toCube.toEquiv.symm w).1,
        c'.dom_subset (c'.toCube.toEquiv.symm w).2⟩ : A)) c'.toCube.pl_symm E.pl)
    have heq : (fun y : Taff '' O₀ => transMap c' y.1) =
        fun y : Taff '' O₀ => (E.toEquiv ⟨(c'.toCube.toEquiv.symm ⟨castVec hc'.symm y.1,
          ⟨fun i => (openCube_subset_cube k (hT_sub y.2)).1 _,
           fun i => (openCube_subset_cube k (hT_sub y.2)).2 _⟩⟩).1,
          c'.dom_subset (c'.toCube.toEquiv.symm _).2⟩).1 := by
      funext y; simp [transMap, dif_pos (openCube_subset_cube k (hT_sub y.2))]
    rwa [heq]
  obtain ⟨W', L', hW'_sub, hW'_open, hW'_ne, hW'_eq⟩ :=
    exists_open_affine_of_isPLMap hT_open (hO₀_ne.image Taff) htrans'_pl
  let W : Set (Euc k) := Taff ⁻¹' W' ∩ O₀
  have hW_open : IsOpen W := (hW'_open.preimage Taff.continuous_of_finiteDimensional).inter hO₀_open
  obtain ⟨w', hw'⟩ := hW'_ne
  obtain ⟨w, hwO₀, hTw⟩ := hW'_sub hw'
  have hwW : w ∈ W := ⟨by simpa [hTw] using hw', hwO₀⟩
  have hW_eq : EqOn (transMap c) (L'.comp Taff) W := by
    intro y hy
    have hTyW' : Taff y ∈ W' := hy.1
    have hL'eq := hW'_eq (Taff y) hTyW'
    have htr_eq : transMap c y = transMap c' (Taff y) := by
      have hyc : y ∈ cube k := openCube_subset_cube k hy.2.2
      have hTyc : Taff y ∈ cube k := openCube_subset_cube k (hT_sub ⟨y, hy.2, rfl⟩)
      simp only [transMap, dif_pos hyc, dif_pos hTyc]
      congr 2; apply Subtype.ext
      have hxU := hO₀_inU y hy.2
      have hTeq := hT_eq y hy.2
      have hcast_eq : (⟨castVec hc'.symm (Taff y), ⟨fun i => hTyc.1 _, fun i => hTyc.2 _⟩⟩ : cube c'.k) =
          c'.toCube.toEquiv ⟨(c.toCube.toEquiv.symm ⟨castVec hc.symm y,
            ⟨fun i => hyc.1 _, fun i => hyc.2 _⟩⟩).1, (hU hxU).2⟩ := by
        apply Subtype.ext; funext i
        change castVec hc'.symm (Taff y) i = _
        rw [hTeq]; simp [castVec, BallChart.map, dif_pos (hU hxU).2]
      rw [hcast_eq, Equiv.symm_apply_apply]
    rw [htr_eq, hL'eq]
    rfl
  have ⟨hdet', hs'⟩ := hε c' W' L' hW'_open (hW'_sub.trans hT_sub) (fun y hy => hW'_eq y hy) w' hw'
  have ⟨hdetc, hsc⟩ := hε c W (L'.comp Taff) hW_open (inter_subset_right.trans inter_subset_right)
    hW_eq w hwW
  have hdet_eq : LinearMap.det (L'.comp Taff).linear = LinearMap.det L'.linear * LinearMap.det g := by
    change LinearMap.det (L'.linear.comp g_k) = LinearMap.det L'.linear * LinearMap.det g
    rw [LinearMap.det_comp]
    congr 1
    exact det_conj_castVec hc g
  rw [hdet_eq] at hdetc hsc
  have hdetg : LinearMap.det g ≠ 0 := right_ne_zero_of_mul hdetc
  rw [signOf_mul_ne_zero hdet' hdetg, hs'] at hsc
  have hsq : signOf (LinearMap.det g) * signOf (LinearMap.det g) = 1 := by
    unfold signOf; split_ifs <;> decide
  calc ε c' = ε c' * (signOf (LinearMap.det g) * signOf (LinearMap.det g)) := by rw [hsq, mul_one]
    _ = (ε c' * signOf (LinearMap.det g)) * signOf (LinearMap.det g) := by rw [mul_assoc]
    _ = ε c * signOf (LinearMap.det g) := by rw [hsc]

end ImplicitAtlas.Full.EQ.MFSimplex.Cells
