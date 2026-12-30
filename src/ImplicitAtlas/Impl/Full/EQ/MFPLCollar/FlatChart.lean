import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.Flatten
import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Flags
import ImplicitAtlas.Impl.Full.EQ.MFOtherFacet.Basic

/-!
# Flattened half-box boundary charts around boundary points

Constructs `FlatChart` around any boundary point `x₀ ∈ B` of a PL manifold with cells `M`.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFWellPosed.Face (cc ci interior_of_chart)
open ImplicitAtlas.Full.EQ.MFWellPosed.Product (openCube)
open ImplicitAtlas.Full.EQ.MFSquare.OppositeProof (top_stratum)
open ImplicitAtlas.Full.EQ.MFSquare.OtherFacetProof (chart_open_of_interior)

namespace ImplicitAtlas.Full.EQ.MFPLCollar

def halfBox (k : ℕ) (hk : 0 < k) (r : ℝ) : Set (Euc k) :=
  Set.univ.pi fun i : Fin k => if i = ⟨0, hk⟩ then Icc 0 (2 * r) else Icc (-r) r

def smallHalfBox (k : ℕ) (hk : 0 < k) (r : ℝ) : Set (Euc k) :=
  Set.univ.pi fun i : Fin k => if i = ⟨0, hk⟩ then Icc 0 r else Icc (-(r / 2)) (r / 2)

lemma isCompactPolyhedron_cube (k : ℕ) : IsCompactPolyhedron (cube k) := by
  obtain ⟨A, hA⟩ := exists_polytope_box (0 : Euc k) (1 : Euc k) (fun _ => zero_le_one)
  refine ⟨{A}, ?_⟩
  rw [Finset.set_biUnion_singleton, hA]
  ext y
  simp only [cube, mem_Icc, mem_univ_pi, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact ⟨fun ⟨h0, h1⟩ i => ⟨h0 i, h1 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

lemma isCompactPolyhedron_halfBox (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    IsCompactPolyhedron (halfBox k hk r) := by
  let lo : Euc k := fun i => if i = ⟨0, hk⟩ then 0 else -r
  let hi : Euc k := fun i => if i = ⟨0, hk⟩ then 2 * r else r
  obtain ⟨A, hA⟩ := exists_polytope_box lo hi fun i => by
    dsimp [lo, hi]; split_ifs <;> linarith
  refine ⟨{A}, ?_⟩
  rw [Finset.set_biUnion_singleton, hA]
  ext w; simp only [halfBox, mem_univ_pi, lo, hi]
  refine forall_congr' fun i => ?_
  split_ifs <;> rfl

lemma isCompactPolyhedron_smallHalfBox (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    IsCompactPolyhedron (smallHalfBox k hk r) := by
  let lo : Euc k := fun i => if i = ⟨0, hk⟩ then 0 else -(r / 2)
  let hi : Euc k := fun i => if i = ⟨0, hk⟩ then r else r / 2
  obtain ⟨A, hA⟩ := exists_polytope_box lo hi fun i => by
    dsimp [lo, hi]; split_ifs <;> linarith
  refine ⟨{A}, ?_⟩
  rw [Finset.set_biUnion_singleton, hA]
  ext w; simp only [smallHalfBox, mem_univ_pi, lo, hi]
  refine forall_congr' fun i => ?_
  split_ifs <;> rfl

lemma smallHalfBox_subset_halfBox (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    smallHalfBox k hk r ⊆ halfBox k hk r := by
  intro w hw i hi
  have h := hw i hi
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> constructor <;> linarith [h.1, h.2]

lemma zero_mem_smallHalfBox (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    (0 : Euc k) ∈ smallHalfBox k hk r := by
  intro i _
  change (0 : ℝ) ∈ if i = ⟨0, hk⟩ then Icc 0 r else Icc (-(r / 2)) (r / 2)
  split_ifs <;> constructor <;> linarith

lemma norm_le_of_mem_halfBox {k : ℕ} {hk : 0 < k} {r : ℝ} (hr : 0 < r)
    {w : Euc k} (hw : w ∈ halfBox k hk r) : ‖w‖ ≤ 2 * r := by
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
  have h := hw i (mem_univ i)
  dsimp only at h
  rw [Real.norm_eq_abs, abs_le]
  split_ifs at h <;> constructor <;> linarith [h.1, h.2]

lemma isCompactPolyhedron_image_pl {a b : ℕ} {P : Set (Euc a)} (hP : IsCompactPolyhedron P)
    {f : Euc a → Euc b} (hf : IsPLMap (Subtype.val : P → Euc a) (fun x => f x.1)) :
    IsCompactPolyhedron (f '' P) := by
  have heq : f '' P = range (fun x : P => f x.1) := by ext y; simp
  rw [heq]
  exact isCompactPolyhedron_range hP hf

lemma bdry_eq_nonInterior (M : PLCellsData) (hM : M.IsPLCells) :
    M.emb '' {x : M.space | M.strat x ≠ M.top} =
      {y ∈ M.carrier | ¬ IsPLInteriorPoint M.topDim M.carrier y} := by
  ext y
  simp only [mem_image, mem_setOf_eq, PLCellsData.carrier, mem_range]
  constructor
  · rintro ⟨x, hne, rfl⟩
    exact ⟨⟨x, rfl⟩, fun hi => hne ((top_stratum hM x).1 hi)⟩
  · rintro ⟨⟨x, rfl⟩, hni⟩
    exact ⟨x, fun he => hni ((top_stratum hM x).2 he), rfl⟩

lemma isCompactPolyhedron_bdry (M : PLCellsData) (hM : M.IsPLCells) :
    IsCompactPolyhedron (M.emb '' {x : M.space | M.strat x ≠ M.top}) := by
  haveI : Finite M.S := hM.2.1
  haveI : Fintype M.S := Fintype.ofFinite M.S
  have heq : M.emb '' {x : M.space | M.strat x ≠ M.top} =
      ⋃ s ∈ Finset.univ.filter (fun s : M.S => s ≠ M.top), M.emb '' M.closedFace s := by
    ext y
    simp only [mem_image, mem_setOf_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨M.strat x, hx, x, le_rfl, rfl⟩
    · rintro ⟨s, hs, x, hxs, rfl⟩
      exact ⟨x, fun he => hs (le_antisymm (hM.2.2.2.1 s) (he ▸ hxs)), rfl⟩
  rw [heq]
  exact isCompactPolyhedron_biUnion _ _ fun s _ => (hM.2.2.2.2 s).2.2.1.1

lemma topDim_pos_of_bdry_nonempty (M : PLCellsData) (hM : M.IsPLCells)
    {x₀ : Euc M.amb} (hx₀ : x₀ ∈ M.emb '' {x : M.space | M.strat x ≠ M.top}) :
    0 < M.topDim := by
  rw [bdry_eq_nonInterior M hM] at hx₀
  by_contra h0
  have hk : M.topDim = 0 := Nat.eq_zero_of_not_pos h0
  have hMan : IsPLManifold M.topDim M.carrier := by
    have h := (hM.2.2.2.2 M.top).2.2.1
    have e : M.closedFace M.top = univ := eq_univ_of_forall fun y => hM.2.2.2.1 _
    rwa [e, image_univ] at h
  obtain ⟨U, hUP, hUnhd, hUball⟩ := hMan.2 x₀ hx₀.1
  obtain ⟨E⟩ := hUball.2
  have hx₀U : x₀ ∈ U := mem_of_mem_nhdsWithin hx₀.1 hUnhd
  apply hx₀.2
  refine ⟨U, hUP, hUnhd, hUball, hx₀U, E, fun i => ?_⟩
  exact Fin.elim0 (hk ▸ i)

/-- A flattened half-box boundary chart around a boundary point `x₀ ∈ B`. -/
structure FlatChart {N k : ℕ} (hk : 0 < k) (P B : Set (Euc N)) (x₀ : Euc N) where
  r : ℝ
  hr : 0 < r
  dom : Set (Euc N)
  dom_sub : dom ⊆ P
  dom_poly : IsCompactPolyhedron dom
  equiv : PLEquiv (Subtype.val : halfBox k hk r → Euc k) (Subtype.val : dom → Euc N)
  map_zero : (equiv.toEquiv ⟨0, smallHalfBox_subset_halfBox k hk hr (zero_mem_smallHalfBox k hk hr)⟩).1 = x₀
  mem_bdry_iff : ∀ w (hw : w ∈ halfBox k hk r), (equiv.toEquiv ⟨w, hw⟩).1 ∈ B ↔ w ⟨0, hk⟩ = 0
  sep : ∃ δ > 0, ∀ w (hw : w ∈ smallHalfBox k hk r), ∀ y ∈ P \ dom,
    δ ≤ ‖(equiv.toEquiv ⟨w, smallHalfBox_subset_halfBox k hk hr hw⟩).1 - y‖

/-- Uniform separation of a compact set `K₁` from `P \ dom` given pointwise balls in `P`. -/
private lemma uniform_sep_of_compact {N : ℕ} {P dom K₁ : Set (Euc N)}
    (hK₁ : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hloc : ∀ x ∈ K₁, ∃ ε > 0, ∀ y ∈ P, ‖y - x‖ < ε → y ∈ dom) :
    ∃ δ > 0, ∀ x ∈ K₁, ∀ y ∈ P \ dom, δ ≤ ‖x - y‖ := by
  choose ε hεpos hεdom using hloc
  have hcov : K₁ ⊆ ⋃ x : K₁, ball x.1 (ε x.1 x.2 / 2) := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hεpos x hx))⟩
  obtain ⟨S, hScov⟩ := hK₁.elim_finite_subcover
    (fun x : K₁ => ball x.1 (ε x.1 x.2 / 2)) (fun _ => isOpen_ball) hcov
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hK₁ne
    have := hScov hx; rw [h] at this; simp at this
  set δ : ℝ := (S.image fun x => ε x.1 x.2 / 2).min' (hSne.image _)
  have hδ : 0 < δ := by
    rw [Finset.lt_min'_iff]
    rintro t ht; obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ht; exact half_pos (hεpos x.1 x.2)
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have hmem := hScov hx
  simp only [mem_iUnion] at hmem
  obtain ⟨x', hx'S, hball⟩ := hmem
  have hle : δ ≤ ε x'.1 x'.2 / 2 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx'S)
  by_contra hlt
  push_neg at hlt
  rw [Metric.mem_ball, dist_eq_norm] at hball
  have hdist : ‖y - x'.1‖ < ε x'.1 x'.2 := by
    have htri := norm_add_le (y - x) (x - x'.1)
    rw [sub_add_sub_cancel] at htri
    rw [norm_sub_rev] at hlt
    linarith
  exact hy.2 (hεdom x'.1 x'.2 y hy.1 hdist)

/-- Shift-and-flip affine bijection at `q ∈ cube k`. -/
private def shiftFlipAff {k : ℕ} (q : Euc k) : Euc k →ᵃ[ℝ] Euc k where
  toFun y i := if q i = 1 then 1 - y i else y i - q i
  linear :=
    { toFun := fun v i => if q i = 1 then -v i else v i
      map_add' := fun x y => by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  map_vadd' p v := by
    funext i
    change (if q i = 1 then 1 - (v i + p i) else (v i + p i) - q i) =
      (if q i = 1 then -v i else v i) + (if q i = 1 then 1 - p i else p i - q i)
    split_ifs <;> ring

private def shiftFlipInvAff {k : ℕ} (q : Euc k) : Euc k →ᵃ[ℝ] Euc k where
  toFun z i := if q i = 1 then 1 - z i else z i + q i
  linear :=
    { toFun := fun v i => if q i = 1 then -v i else v i
      map_add' := fun x y => by funext i; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  map_vadd' p v := by
    funext i
    change (if q i = 1 then 1 - (v i + p i) else (v i + p i) + q i) =
      (if q i = 1 then -v i else v i) + (if q i = 1 then 1 - p i else p i + q i)
    split_ifs <;> ring

private lemma shiftFlip_inv_apply {k : ℕ} (q y : Euc k) :
    shiftFlipInvAff q (shiftFlipAff q y) = y := by
  funext i
  change (if q i = 1 then 1 - (if q i = 1 then 1 - y i else y i - q i)
    else (if q i = 1 then 1 - y i else y i - q i) + q i) = y i
  split_ifs <;> ring

private lemma shiftFlip_apply_inv {k : ℕ} (q z : Euc k) :
    shiftFlipAff q (shiftFlipInvAff q z) = z := by
  funext i
  change (if q i = 1 then 1 - (if q i = 1 then 1 - z i else z i + q i)
    else (if q i = 1 then 1 - z i else z i + q i) - q i) = z i
  split_ifs <;> ring

private lemma norm_shiftFlipInv_sub {k : ℕ} (q z : Euc k) :
    ‖shiftFlipInvAff q z - q‖ = ‖z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => ?_
    have hi : ‖(shiftFlipInvAff q z - q) i‖ = ‖z i‖ := by
      change ‖(if q i = 1 then 1 - z i else z i + q i) - q i‖ = ‖z i‖
      split_ifs with h
      · rw [h]; ring_nf; rw [norm_neg]
      · ring_nf
    rw [hi]; exact norm_le_pi_norm z i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : ‖z i‖ = ‖(shiftFlipInvAff q z - q) i‖ := by
      change ‖z i‖ = ‖(if q i = 1 then 1 - z i else z i + q i) - q i‖
      split_ifs with h
      · rw [h]; ring_nf; rw [norm_neg]
      · ring_nf
    rw [hi]; exact norm_le_pi_norm _ i

set_option maxHeartbeats 800000 in
/-- Every boundary point of a PL manifold with cells admits a flattened half-box chart. -/
theorem exists_flatChart (M : PLCellsData) (hM : M.IsPLCells)
    {x₀ : Euc M.amb} (hx₀ : x₀ ∈ M.emb '' {x : M.space | M.strat x ≠ M.top}) :
    Nonempty (FlatChart (topDim_pos_of_bdry_nonempty M hM hx₀)
      M.carrier (M.emb '' {x : M.space | M.strat x ≠ M.top}) x₀) := by
  set P := M.carrier
  set B := M.emb '' {x : M.space | M.strat x ≠ M.top}
  set k := M.topDim
  have hk : 0 < k := topDim_pos_of_bdry_nonempty M hM hx₀
  have hBeq : B = {y ∈ P | ¬ IsPLInteriorPoint k P y} := bdry_eq_nonInterior M hM
  have hx₀P : x₀ ∈ P := (hBeq ▸ hx₀).1
  have hx₀ni : ¬ IsPLInteriorPoint k P x₀ := (hBeq ▸ hx₀).2
  have hMan : IsPLManifold k P := by
    have h := (hM.2.2.2.2 M.top).2.2.1
    have e : M.closedFace M.top = univ := eq_univ_of_forall fun y => hM.2.2.2.1 _
    rwa [e, image_univ] at h
  obtain ⟨U, hUP, hUnhd, hUball⟩ := hMan.2 x₀ hx₀P
  obtain ⟨E⟩ := hUball.2
  have hx₀U : x₀ ∈ U := mem_of_mem_nhdsWithin hx₀P hUnhd
  let c : BallChart P := ⟨k, U, hUP, hUball, ⟨x₀, hx₀P, hUnhd⟩, E⟩
  let q : Euc k := (E.toEquiv ⟨x₀, hx₀U⟩).1
  have hq_cube : q ∈ cube k := (E.toEquiv ⟨x₀, hx₀U⟩).2
  have hq_not_open : q ∉ openCube k := fun hqo =>
    hx₀ni ⟨U, hUP, hUnhd, hUball, hx₀U, E, fun i => hqo i (mem_univ i)⟩
  let I : Finset (Fin k) := Finset.univ.filter fun i => q i = 0 ∨ q i = 1
  have hIne : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hq_not_open
    intro i _
    have hi : i ∉ I := by rw [h]; exact Finset.not_mem_empty i
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact ⟨lt_of_le_of_ne (hq_cube.1 i) (Ne.symm hi.1), lt_of_le_of_ne (hq_cube.2 i) hi.2⟩
  obtain ⟨i₀, hi₀⟩ := hIne
  let T := shiftFlipAff q
  let Tinv := shiftFlipInvAff q
  have hTinv0 : Tinv 0 = q := by
    funext i; change (if q i = 1 then 1 - (0 : ℝ) else 0 + q i) = q i
    split_ifs with h <;> linarith
  have hnorm_T : ∀ y, ‖T y‖ = ‖y - q‖ := fun y => by
    have := norm_shiftFlipInv_sub q (T y); rw [shiftFlip_inv_apply] at this; exact this.symm
  let dFun : Fin k → ℝ := fun i => if i ∈ I then 1 / 2 else min (q i) (1 - q i)
  have hdPos : ∀ i, 0 < dFun i := fun i => by
    dsimp [dFun]
    split_ifs with hi
    · norm_num
    · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
      have h0 : 0 ≤ q i := hq_cube.1 i
      have h1 : q i ≤ 1 := hq_cube.2 i
      exact lt_min (lt_of_le_of_ne h0 (Ne.symm hi.1)) (by linarith [lt_of_le_of_ne h1 hi.2])
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set δ : ℝ := (Finset.univ.image dFun).min' (huniv_ne.image dFun)
  have hδ : 0 < δ := by
    rw [Finset.lt_min'_iff]
    rintro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy; exact hdPos i
  have hδ_le : ∀ i, δ ≤ dFun i := fun i => Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hδ_half : δ ≤ 1 / 2 := by
    have := hδ_le i₀; simp only [dFun, if_pos hi₀] at this; exact this
  have hTinv_cube : ∀ z, ‖z‖ < δ → (Tinv z ∈ cube k ↔ ∀ i ∈ I, 0 ≤ z i) := fun z hz => by
    constructor
    · intro hzc i hi
      have h0 : 0 ≤ Tinv z i := hzc.1 i
      have h1 : Tinv z i ≤ 1 := hzc.2 i
      change 0 ≤ (if q i = 1 then 1 - z i else z i + q i) at h0
      change (if q i = 1 then 1 - z i else z i + q i) ≤ 1 at h1
      rcases (Finset.mem_filter.1 hi).2 with hq0 | hq1
      · rw [if_neg (by linarith), hq0, add_zero] at h0; exact h0
      · rw [if_pos hq1] at h1; linarith
    · intro hnn
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hzi : |z i| < δ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) hz
        change 0 ≤ if q i = 1 then 1 - z i else z i + q i
        by_cases hi : i ∈ I
        · rcases (Finset.mem_filter.1 hi).2 with hq0 | hq1
          · rw [if_neg (by linarith), hq0, add_zero]; exact hnn i hi
          · rw [if_pos hq1]; linarith [(abs_lt.1 hzi).2]
        · have hle : δ ≤ min (q i) (1 - q i) := by
            have := hδ_le i; simp only [dFun, if_neg hi] at this; exact this
          have hqi1 : q i ≠ 1 := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h⟩)
          rw [if_neg hqi1]; linarith [(abs_lt.1 hzi).1, min_le_left (q i) (1 - q i)]
      · have hzi : |z i| < δ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) hz
        change (if q i = 1 then 1 - z i else z i + q i) ≤ 1
        by_cases hi : i ∈ I
        · rcases (Finset.mem_filter.1 hi).2 with hq0 | hq1
          · rw [if_neg (by linarith), hq0, add_zero]; linarith [(abs_lt.1 hzi).2]
          · rw [if_pos hq1]; linarith [hnn i hi]
        · have hle : δ ≤ min (q i) (1 - q i) := by
            have := hδ_le i; simp only [dFun, if_neg hi] at this; exact this
          have hqi1 : q i ≠ 1 := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h⟩)
          rw [if_neg hqi1]; linarith [(abs_lt.1 hzi).2, min_le_right (q i) (1 - q i)]
  have hTinv_open : ∀ z, ‖z‖ < δ → (Tinv z ∈ openCube k ↔ ∀ i ∈ I, 0 < z i) := fun z hz => by
    constructor
    · intro hzo i hi
      have ⟨h0, h1⟩ := hzo i (mem_univ i)
      change 0 < (if q i = 1 then 1 - z i else z i + q i) at h0
      change (if q i = 1 then 1 - z i else z i + q i) < 1 at h1
      rcases (Finset.mem_filter.1 hi).2 with hq0 | hq1
      · rw [if_neg (by linarith), hq0, add_zero] at h0; exact h0
      · rw [if_pos hq1] at h1; linarith
    · intro hpos i _
      have hzi : |z i| < δ := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z i) hz
      change 0 < (if q i = 1 then 1 - z i else z i + q i) ∧
        (if q i = 1 then 1 - z i else z i + q i) < 1
      by_cases hi : i ∈ I
      · rcases (Finset.mem_filter.1 hi).2 with hq0 | hq1
        · rw [if_neg (by linarith), hq0, add_zero]
          exact ⟨hpos i hi, by linarith [(abs_lt.1 hzi).2]⟩
        · rw [if_pos hq1]
          exact ⟨by linarith [(abs_lt.1 hzi).2], by linarith [hpos i hi]⟩
      · have hle : δ ≤ min (q i) (1 - q i) := by
          have := hδ_le i; simp only [dFun, if_neg hi] at this; exact this
        have hqi1 : q i ≠ 1 := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr h⟩)
        rw [if_neg hqi1]
        exact ⟨by linarith [(abs_lt.1 hzi).1, min_le_left (q i) (1 - q i)],
          by linarith [(abs_lt.1 hzi).2, min_le_right (q i) (1 - q i)]⟩
  let sw : Euc k →ᵃ[ℝ] Euc k :=
    LinearMap.toAffineMap
      { toFun := fun v j => v (Equiv.swap ⟨0, hk⟩ i₀ j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hsw_inv : ∀ v, sw (sw v) = v := fun v => by
    funext j; change v (Equiv.swap ⟨0, hk⟩ i₀ (Equiv.swap ⟨0, hk⟩ i₀ j)) = v j; simp
  have hsw_norm : ∀ v, ‖sw v‖ = ‖v‖ := fun v => by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun j => norm_le_pi_norm v _
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (sw v))).2 fun j => ?_
      have h : sw v (Equiv.swap ⟨0, hk⟩ i₀ j) = v j := by
        change v (Equiv.swap ⟨0, hk⟩ i₀ (Equiv.swap ⟨0, hk⟩ i₀ j)) = v j; simp
      rw [← h]; exact norm_le_pi_norm (sw v) _
  let ψ : Euc k → Euc k := fun w => Tinv (unflattenMap I i₀ hi₀ (sw w))
  let φinv : Euc k → Euc k := fun y => sw (flattenMap I i₀ hi₀ (T y))
  have hφψ : ∀ w, φinv (ψ w) = w := fun w => by
    dsimp [φinv, ψ]; rw [shiftFlip_apply_inv, flatten_unflatten, hsw_inv]
  have hψφ : ∀ y, ψ (φinv y) = y := fun y => by
    dsimp [φinv, ψ]; rw [hsw_inv, unflatten_flatten, shiftFlip_inv_apply]
  have hψ0 : ψ 0 = q := by
    have hsw0 : sw 0 = 0 := by funext j; rfl
    dsimp [ψ]; rw [hsw0, unflatten_zero, hTinv0]
  obtain ⟨Ω, hΩopen, hx₀Ω, hΩsub⟩ := mem_nhdsWithin.1 hUnhd
  have hEsymm_cont : Continuous (fun y : cube k => (E.toEquiv.symm y).1) :=
    IsPLMap.continuous_induced E.pl_symm
  have hpreΩ : IsOpen ((fun y : cube k => (E.toEquiv.symm y).1) ⁻¹' Ω) :=
    hΩopen.preimage hEsymm_cont
  have hq_preΩ : (⟨q, hq_cube⟩ : cube k) ∈ (fun y : cube k => (E.toEquiv.symm y).1) ⁻¹' Ω := by
    have hq_eq : (⟨q, hq_cube⟩ : cube k) = E.toEquiv ⟨x₀, hx₀U⟩ := Subtype.ext rfl
    simp only [mem_preimage, hq_eq, Equiv.symm_apply_apply]; exact hx₀Ω
  obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.1 hpreΩ ⟨q, hq_cube⟩ hq_preΩ
  set r : ℝ := min (δ / 8) (η / 8)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hψ_small : ∀ w ∈ halfBox k hk r, ‖unflattenMap I i₀ hi₀ (sw w)‖ < min δ η := fun w hw => by
    have h1 := norm_unflatten_le I i₀ hi₀ (sw w); rw [hsw_norm] at h1
    have h2 := norm_le_of_mem_halfBox hr hw
    have hr1 : r ≤ δ / 8 := min_le_left _ _
    have hr2 : r ≤ η / 8 := min_le_right _ _
    have h3 : ‖unflattenMap I i₀ hi₀ (sw w)‖ ≤ 6 * r := by linarith
    exact lt_of_le_of_lt h3 (lt_min (by linarith) (by linarith))
  have hψ_cube : ∀ w ∈ halfBox k hk r, ψ w ∈ cube k := fun w hw => by
    have hs := lt_of_lt_of_le (hψ_small w hw) (min_le_left _ _)
    rw [hTinv_cube _ hs, flatten_nonneg_iff I i₀ hi₀, flatten_unflatten]
    have h0 := hw ⟨0, hk⟩ (mem_univ _); dsimp only at h0; rw [if_pos rfl] at h0
    have : sw w i₀ = w ⟨0, hk⟩ := by change w (Equiv.swap ⟨0, hk⟩ i₀ i₀) = w ⟨0, hk⟩; simp
    rw [this]; exact h0.1
  have hψ_memΩ : ∀ w (hw : w ∈ halfBox k hk r),
      (E.toEquiv.symm ⟨ψ w, hψ_cube w hw⟩).1 ∈ Ω := fun w hw => by
    apply hηsub
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    change ‖Tinv (unflattenMap I i₀ hi₀ (sw w)) - q‖ < η
    rw [norm_shiftFlipInv_sub]
    exact lt_of_lt_of_le (hψ_small w hw) (min_le_right _ _)
  let fwd : halfBox k hk r → Euc M.amb := fun w => (E.toEquiv.symm ⟨ψ w.1, hψ_cube w.1 w.2⟩).1
  let dom : Set (Euc M.amb) := range fwd
  have hdom_subU : dom ⊆ U := by rintro _ ⟨w, rfl⟩; exact (E.toEquiv.symm _).2
  have hdom_subP : dom ⊆ P := hdom_subU.trans hUP
  have hfwd_pl : IsPLMap (Subtype.val : halfBox k hk r → Euc k) fwd := by
    have hhb := isCompactPolyhedron_halfBox k hk hr
    have h1 := isPLMap_affine hhb sw
    have hsw_poly := isCompactPolyhedron_affine_image hhb sw
    have h2 : IsPLMap (Subtype.val : halfBox k hk r → Euc k)
        (fun w => unflattenMap I i₀ hi₀ (sw w.1)) :=
      IsPLMap.comp (e' := Subtype.val)
        (h := fun w : halfBox k hk r => (⟨sw w.1, mem_image_of_mem _ w.2⟩ : ↥(sw '' halfBox k hk r)))
        h1 (isPLMap_unflatten I i₀ hi₀ hsw_poly)
    have h3 : IsPLMap (Subtype.val : halfBox k hk r → Euc k) (fun w => ψ w.1) :=
      IsPLMap.comp (e' := Subtype.val)
        (h := fun w : halfBox k hk r =>
          (⟨unflattenMap I i₀ hi₀ (sw w.1), mem_image_of_mem _ (mem_image_of_mem _ w.2)⟩ :
            ↥(unflattenMap I i₀ hi₀ '' (sw '' halfBox k hk r))))
        h2 (isPLMap_affine (isCompactPolyhedron_image_pl hsw_poly (isPLMap_unflatten I i₀ hi₀ hsw_poly)) Tinv)
    exact IsPLMap.comp (e' := Subtype.val)
      (h := fun w : halfBox k hk r => (⟨ψ w.1, hψ_cube w.1 w.2⟩ : cube k)) h3 E.pl_symm
  have hdom_poly : IsCompactPolyhedron dom :=
    isCompactPolyhedron_range (isCompactPolyhedron_halfBox k hk hr) hfwd_pl
  have hφinv_pl : IsPLMap (Subtype.val : cube k → Euc k) (fun y => φinv y.1) := by
    have hcube_poly := isCompactPolyhedron_cube k
    have hT_pl := isPLMap_affine hcube_poly T
    have hT_poly := isCompactPolyhedron_affine_image hcube_poly T
    have hfl_pl : IsPLMap (Subtype.val : cube k → Euc k) (fun y => flattenMap I i₀ hi₀ (T y.1)) :=
      IsPLMap.comp (e' := Subtype.val)
        (h := fun y : cube k => (⟨T y.1, mem_image_of_mem _ y.2⟩ : ↥(T '' cube k)))
        hT_pl (isPLMap_flatten I i₀ hi₀ hT_poly)
    have hfl_poly := isCompactPolyhedron_image_pl hT_poly (isPLMap_flatten I i₀ hi₀ hT_poly)
    exact IsPLMap.comp (e' := Subtype.val)
      (h := fun y : cube k =>
        (⟨flattenMap I i₀ hi₀ (T y.1), mem_image_of_mem _ (mem_image_of_mem _ y.2)⟩ :
          ↥(flattenMap I i₀ hi₀ '' (T '' cube k))))
      hfl_pl (isPLMap_affine hfl_poly sw)
  let equivFun : halfBox k hk r ≃ dom :=
    { toFun := fun w => ⟨fwd w, mem_range_self w⟩
      invFun := fun x =>
        ⟨φinv (E.toEquiv ⟨x.1, hdom_subU x.2⟩).1, by
          obtain ⟨w, hw⟩ := x.2
          have hx : (⟨x.1, hdom_subU x.2⟩ : U) = E.toEquiv.symm ⟨ψ w.1, hψ_cube w.1 w.2⟩ :=
            Subtype.ext hw.symm
          rw [hx, Equiv.apply_symm_apply, hφψ]; exact w.2⟩
      left_inv := fun w => Subtype.ext (by
        have hx : (⟨fwd w, hdom_subU (mem_range_self w)⟩ : U) =
            E.toEquiv.symm ⟨ψ w.1, hψ_cube w.1 w.2⟩ := rfl
        simp only [hx, Equiv.apply_symm_apply, hφψ])
      right_inv := fun x => Subtype.ext (by
        obtain ⟨w, hw⟩ := x.2
        have hx : (⟨x.1, hdom_subU x.2⟩ : U) = E.toEquiv.symm ⟨ψ w.1, hψ_cube w.1 w.2⟩ :=
          Subtype.ext hw.symm
        simp only [fwd, hx, Equiv.apply_symm_apply, hφψ, hψφ]
        exact hw) }
  have hinv_pl : IsPLMap (Subtype.val : dom → Euc M.amb) (fun x => (equivFun.symm x).1) := by
    have hdom_in_U : IsPLMap (Subtype.val : dom → Euc M.amb)
        (fun x => (E.toEquiv ⟨x.1, hdom_subU x.2⟩).1) := by
      obtain ⟨TE, hcov, haff⟩ := E.pl
      refine ⟨TE, fun _ ⟨x, hx⟩ => hx ▸ hcov ⟨⟨x.1, hdom_subU x.2⟩, rfl⟩, fun σ hσ => ?_⟩
      obtain ⟨L, hL⟩ := haff σ hσ
      exact ⟨L, fun x hx => hL ⟨x.1, hdom_subU x.2⟩ hx⟩
    exact IsPLMap.comp (e' := Subtype.val)
      (h := fun x : dom => E.toEquiv ⟨x.1, hdom_subU x.2⟩) hdom_in_U hφinv_pl
  let plEq : PLEquiv (Subtype.val : halfBox k hk r → Euc k) (Subtype.val : dom → Euc M.amb) :=
    { toEquiv := equivFun, pl := hfwd_pl, pl_symm := hinv_pl }
  -- Prove uniform separation of `fwd '' smallHalfBox` from `P \ dom`.
  let K₁ : Set (Euc M.amb) :=
    (fun w : smallHalfBox k hk r => fwd ⟨w.1, smallHalfBox_subset_halfBox k hk hr w.2⟩) '' univ
  have hK₁comp : IsCompact K₁ := by
    have hsc := isCompactPolyhedron_isCompact (isCompactPolyhedron_smallHalfBox k hk hr)
    haveI : CompactSpace (smallHalfBox k hk r) := isCompact_iff_compactSpace.1 hsc
    exact isCompact_univ.image ((IsPLMap.continuous_induced hfwd_pl).comp
      (Continuous.subtype_mk continuous_subtype_val _))
  have hK₁ne : K₁.Nonempty := ⟨_, ⟨⟨0, zero_mem_smallHalfBox k hk hr⟩, mem_univ _, rfl⟩⟩
  have hE_cont : Continuous (fun x : U => (E.toEquiv x).1) := IsPLMap.continuous_induced E.pl
  have hφinv_cont : Continuous (fun y : cube k => φinv y.1) := IsPLMap.continuous_induced hφinv_pl
  obtain ⟨δs, hδs, hsepK₁⟩ := uniform_sep_of_compact (P := P) (dom := dom) hK₁comp hK₁ne (by
    rintro _ ⟨⟨w, hw⟩, -, rfl⟩
    have hw' := smallHalfBox_subset_halfBox k hk hr hw
    set x := fwd ⟨w, hw'⟩
    obtain ⟨ε₁, hε₁, hε₁Ω⟩ := Metric.isOpen_iff.1 hΩopen x (hψ_memΩ w hw')
    have hxU : x ∈ U := hdom_subU ⟨⟨w, hw'⟩, rfl⟩
    have hEx : (E.toEquiv ⟨x, hxU⟩).1 = ψ w := by
      have : (⟨x, hxU⟩ : U) = E.toEquiv.symm ⟨ψ w, hψ_cube w hw'⟩ := rfl
      rw [this, Equiv.apply_symm_apply]
    have hEx_dist : ‖(E.toEquiv ⟨x, hxU⟩).1 - q‖ < δ := by
      rw [hEx]; change ‖Tinv (unflattenMap I i₀ hi₀ (sw w)) - q‖ < δ
      rw [norm_shiftFlipInv_sub]; exact lt_of_lt_of_le (hψ_small w hw') (min_le_left _ _)
    have hcomp_cont : Continuous (fun u : U => φinv (E.toEquiv u).1) :=
      hφinv_cont.comp (Continuous.subtype_mk hE_cont _)
    have h1 : ∀ᶠ u : U in 𝓝 ⟨x, hxU⟩, ‖(E.toEquiv u).1 - q‖ < δ :=
      ((hE_cont.sub continuous_const).norm).continuousAt (Iio_mem_nhds hEx_dist)
    have h2 : ∀ᶠ u : U in 𝓝 ⟨x, hxU⟩, ‖φinv (E.toEquiv u).1 - w‖ < r / 2 :=
      ((hcomp_cont.sub continuous_const).norm).continuousAt
        (Iio_mem_nhds (by rw [hEx, hφψ, sub_self, norm_zero]; positivity))
    obtain ⟨ε₂, hε₂, hε₂sub⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun y hyP hyx => ?_⟩
    have hyΩ : y ∈ Ω := hε₁Ω (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hyx (min_le_left _ _))
    have hyU : y ∈ U := hΩsub ⟨hyΩ, hyP⟩
    have hpair := hε₂sub (show dist (⟨y, hyU⟩ : U) ⟨x, hxU⟩ < ε₂ by
      rw [Subtype.dist_eq, dist_eq_norm]; exact lt_of_lt_of_le hyx (min_le_right _ _))
    have hTy_small : ‖T (E.toEquiv ⟨y, hyU⟩).1‖ < δ := by rw [hnorm_T]; exact hpair.1
    have hTy_nn : 0 ≤ φinv (E.toEquiv ⟨y, hyU⟩).1 ⟨0, hk⟩ := by
      have hcube_y : Tinv (T (E.toEquiv ⟨y, hyU⟩).1) ∈ cube k := by
        rw [shiftFlip_inv_apply]; exact (E.toEquiv ⟨y, hyU⟩).2
      have hfl := (flatten_nonneg_iff I i₀ hi₀ _).1 ((hTinv_cube _ hTy_small).1 hcube_y)
      simpa [φinv, sw] using hfl
    have hw'_mem : φinv (E.toEquiv ⟨y, hyU⟩).1 ∈ halfBox k hk r := by
      intro j _
      have hjw := hw j (mem_univ j)
      have hdiff : |φinv (E.toEquiv ⟨y, hyU⟩).1 j - w j| < r / 2 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (φinv (E.toEquiv ⟨y, hyU⟩).1 - w) j) hpair.2
      dsimp only at hjw ⊢
      split_ifs with hj0
      · rw [hj0] at hjw hdiff ⊢; rw [if_pos rfl] at hjw
        exact ⟨hTy_nn, by linarith [(abs_lt.1 hdiff).2, hjw.2]⟩
      · rw [if_neg hj0] at hjw
        exact ⟨by linarith [(abs_lt.1 hdiff).1, hjw.1], by linarith [(abs_lt.1 hdiff).2, hjw.2]⟩
    refine ⟨⟨φinv (E.toEquiv ⟨y, hyU⟩).1, hw'_mem⟩, ?_⟩
    change (E.toEquiv.symm ⟨ψ (φinv (E.toEquiv ⟨y, hyU⟩).1), _⟩).1 = y
    have hψy : (⟨ψ (φinv (E.toEquiv ⟨y, hyU⟩).1), hψ_cube _ hw'_mem⟩ : cube k) =
        E.toEquiv ⟨y, hyU⟩ := Subtype.ext (hψφ _)
    rw [hψy, Equiv.symm_apply_apply])
  refine ⟨{
    r := r, hr := hr, dom := dom, dom_sub := hdom_subP, dom_poly := hdom_poly, equiv := plEq
    map_zero := by
      change (E.toEquiv.symm ⟨ψ 0, hψ_cube 0 (smallHalfBox_subset_halfBox k hk hr (zero_mem_smallHalfBox k hk hr))⟩).1 = x₀
      have h1 : (⟨ψ 0, hψ_cube 0 (smallHalfBox_subset_halfBox k hk hr (zero_mem_smallHalfBox k hk hr))⟩ : cube k) =
          E.toEquiv ⟨x₀, hx₀U⟩ := Subtype.ext hψ0
      exact congrArg Subtype.val ((congrArg E.toEquiv.symm h1).trans (Equiv.symm_apply_apply _ _))
    mem_bdry_iff := fun w hw => by
      set x := (plEq.toEquiv ⟨w, hw⟩).1
      have hxP : x ∈ P := hdom_subP (plEq.toEquiv ⟨w, hw⟩).2
      have hxΩ : x ∈ Ω := hψ_memΩ w hw
      have hxU : x ∈ U := hΩsub ⟨hxΩ, hxP⟩
      have hU_nhd_x : U ∈ 𝓝[P] x := mem_nhdsWithin.2 ⟨Ω, hΩopen, hxΩ, hΩsub⟩
      have hcc_x : cc c rfl x = ψ w := by
        have h1 : (⟨x, hxU⟩ : U) = E.toEquiv.symm ⟨ψ w, hψ_cube w hw⟩ := rfl
        have h2 : c.map x = (E.toEquiv ⟨x, hxU⟩).1 := dif_pos hxU
        change castVec rfl (c.map x) = ψ w
        rw [h2, h1, Equiv.apply_symm_apply]; rfl
      have hs := lt_of_lt_of_le (hψ_small w hw) (min_le_left _ _)
      have h0_le : 0 ≤ w ⟨0, hk⟩ := by
        have h0 := hw ⟨0, hk⟩ (mem_univ _); dsimp only at h0; rw [if_pos rfl] at h0; exact h0.1
      have hopen_iff : IsPLInteriorPoint k P x ↔ 0 < w ⟨0, hk⟩ := by
        constructor
        · intro hint
          have ho := chart_open_of_interior hint c rfl hU_nhd_x
          rw [hcc_x] at ho
          have hfl := (flatten_pos_iff I i₀ hi₀ _).1 ((hTinv_open _ hs).1 ho)
          rw [flatten_unflatten] at hfl
          have : sw w i₀ = w ⟨0, hk⟩ := by change w (Equiv.swap ⟨0, hk⟩ i₀ i₀) = w ⟨0, hk⟩; simp
          rwa [this] at hfl
        · intro hwpos
          have hfl : 0 < flattenMap I i₀ hi₀ (unflattenMap I i₀ hi₀ (sw w)) i₀ := by
            rw [flatten_unflatten]
            have : sw w i₀ = w ⟨0, hk⟩ := by change w (Equiv.swap ⟨0, hk⟩ i₀ i₀) = w ⟨0, hk⟩; simp
            rwa [this]
          exact interior_of_chart c rfl hU_nhd_x hxU (hcc_x.symm ▸ (hTinv_open _ hs).2 ((flatten_pos_iff I i₀ hi₀ _).2 hfl))
      rw [hBeq]
      simp only [mem_setOf_eq, hxP, true_and, hopen_iff, not_lt]
      exact ⟨fun hle => le_antisymm hle h0_le, fun he => he ▸ le_rfl⟩
    sep := ⟨δs, hδs, fun w hw y hy => hsepK₁ _ ⟨⟨w, hw⟩, mem_univ _, rfl⟩ y hy⟩
  }⟩

end ImplicitAtlas.Full.EQ.MFPLCollar

end
