import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout.Side

/-!
# The triangulation of one side

The vertices are the cells; over the faces of the distinguished subcomplex the representative
point of a cell is determined by the representative point `c` of its image in `ℝⁿ`.  Chains of
cells, placed on any vertex set containing the cells, triangulate `|C|`.
-/

noncomputable section

open Finset
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout

open ImplicitAtlas.Specs.Full.XP.TrfFitting

variable {n : ℕ} {M : Type} [Fintype M] {h : M → VFC.Rn n → ℝ} {T : Type} [Fintype T]
  {q : T → VFC.Rn n}

/-- The cells of a side. -/
abbrev Cell (lam : M → (VFC.Rn n →ₗ[ℝ] ℝ)) (kap : M → ℝ) (S : Side n M h T q) :=
  Vx (cellL lam q) (cellC kap) (real S.C)

variable (lam : M → (VFC.Rn n →ₗ[ℝ] ℝ)) (kap : M → ℝ) (S : Side n M h T q)
  (c : (M → SignType) → VFC.Rn n)
  (hh : ∀ m z, h m z = lam m z + kap m) (hc : ∀ z, sgM h (c (sgM h z)) = sgM h z)

theorem realizer (s : Cell lam kap S) :
    ∃ x ∈ real S.C, sg (cellL lam q) (cellC kap) x = s.1 :=
  (mem_filter.1 s.2).2

/-- The representative point of a cell. -/
def cellPt (s : Cell lam kap S) : T → ℝ :=
  if supp s.1 ∈ S.A then S.g (supp s.1) (c (mpart s.1)) else (realizer lam kap S s).choose

include hh hc in
theorem canon (s : Cell lam kap S) (ha : supp s.1 ∈ S.A) :
    S.g (supp s.1) (c (mpart s.1)) ∈ real S.C ∧
      sg (cellL lam q) (cellC kap) (S.g (supp s.1) (c (mpart s.1))) = s.1 ∧
      lin q (S.g (supp s.1) (c (mpart s.1))) = c (mpart s.1) ∧
      sgM h (c (mpart s.1)) = mpart s.1 := by
  obtain ⟨x, hx, hsx⟩ := realizer lam kap S s
  obtain ⟨hxf, hxC⟩ := mem_face_supp lam kap S.hC hx hsx
  have hm : mpart s.1 = sgM h (lin q x) := by
    funext m
    show s.1 (.inr (.inr m)) = SignType.sign (h m (lin q x))
    rw [← hsx, sg_pull, hh]
  have hc' : sgM h (c (mpart s.1)) = mpart s.1 := by
    rw [hm]
    exact hc _
  have hsame : ∀ m, SignType.sign (h m (c (mpart s.1))) = SignType.sign (h m (lin q x)) := by
    intro m
    exact (congrFun hc' m).trans (congrFun hm m)
  obtain ⟨hy, hlin⟩ := S.transfer ha hxf (z := c (mpart s.1)) fun m => Or.inr (hsame m)
  have hx0 : ∀ v ∉ supp s.1, x v = 0 := fun v hv => by_contra fun e => hv (hxf.2.2 v e)
  have hg : S.g (supp s.1) (lin q x) = x := S.left _ ha x hxf.2.1 hx0
  refine ⟨mem_real.2 ⟨_, hxC, hy⟩, ?_, hlin, hc'⟩
  funext k
  rcases k with v | u | m
  · rw [← hsx, sg_coord, sg_coord, hsx]
    have h1 := hsame (S.k _ ha (.inl v))
    rwa [S.coord _ ha, S.coord _ ha, hg] at h1
  · cases u
    rw [← hsx, sg_total, sg_total, hsx, hy.2.1, hxf.2.1]
  · rw [sg_pull, ← hh, hlin]
    exact congrFun hc' m

include hh hc in
theorem cellPt_spec (s : Cell lam kap S) :
    cellPt lam kap S c s ∈ real S.C ∧
      sg (cellL lam q) (cellC kap) (cellPt lam kap S c s) = s.1 := by
  unfold cellPt
  split
  next ha => exact ⟨(canon lam kap S c hh hc s ha).1, (canon lam kap S c hh hc s ha).2.1⟩
  next => exact (realizer lam kap S s).choose_spec

/-- The representative points of a side. -/
def cellReps : Reps (cellL lam q) (cellC kap) (real S.C) where
  pt := cellPt lam kap S c
  mem s := (cellPt_spec lam kap S c hh hc s).1
  sg_eq s := (cellPt_spec lam kap S c hh hc s).2

include hh hc in
theorem cellPt_canon (s : Cell lam kap S) (ha : supp s.1 ∈ S.A) :
    lin q (cellPt lam kap S c s) = c (mpart s.1) ∧ sgM h (c (mpart s.1)) = mpart s.1 := by
  have e : cellPt lam kap S c s = S.g (supp s.1) (c (mpart s.1)) := by
    unfold cellPt
    rw [if_pos ha]
  rw [e]
  exact ⟨(canon lam kap S c hh hc s ha).2.2.1, (canon lam kap S c hh hc s ha).2.2.2⟩

include hh hc in
theorem cellPt_face (s : Cell lam kap S) :
    cellPt lam kap S c s ∈ face (supp s.1) ∧ supp s.1 ∈ S.C :=
  mem_face_supp lam kap S.hC (cellPt_spec lam kap S c hh hc s).1
    (cellPt_spec lam kap S c hh hc s).2

theorem supp_mono {s t : T ⊕ Unit ⊕ M → SignType} (hle : Le s t) : supp s ⊆ supp t := by
  intro v hv
  have h1 := (mem_filter.1 hv).2
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases hle (.inl v) with e | e
  · exact absurd e h1
  · rwa [← e]

/-- The chains of cells lying in a face. -/
def chains : Finset (Finset (Cell lam kap S)) :=
  univ.filter fun D => (∀ a ∈ D, ∀ b ∈ D, Le a.1 b.1 ∨ Le b.1 a.1) ∧
    ∃ A ∈ S.C, ∀ s ∈ D, cellPt lam kap S c s ∈ face A

/-- The chains placed on a vertex set `W`. -/
def cplx {W : Type} (j : Cell lam kap S → W) : Finset (Finset W) :=
  (chains lam kap S c).image fun D => D.image j

theorem cplx_isComplex {W : Type} (j : Cell lam kap S → W) : IsComplex (cplx lam kap S c j) := by
  intro B hB B' hB'
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hB
  obtain ⟨-, h1, A, hA, h2⟩ := mem_filter.1 hD
  refine mem_image.2 ⟨D.filter fun s => j s ∈ B', mem_filter.2 ⟨mem_univ _,
    fun a ha b hb => h1 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1, A, hA,
    fun s hs => h2 s (mem_filter.1 hs).1⟩, ?_⟩
  ext w
  constructor
  · intro hw
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
    exact (mem_filter.1 hs).2
  · intro hw
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (hB' hw)
    exact mem_image_of_mem _ (mem_filter.2 ⟨hs, hw⟩)

theorem cplx_face {W : Type} (j : Cell lam kap S → W) (a : W → T → ℝ)
    (haj : ∀ s, a (j s) = cellPt lam kap S c s) :
    ∀ B ∈ cplx lam kap S c j, ∃ A ∈ S.C, ∀ w ∈ B, a w ∈ face A := by
  intro B hB
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hB
  obtain ⟨-, -, A, hA, h2⟩ := mem_filter.1 hD
  refine ⟨A, hA, fun w hw => ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
  rw [haj]
  exact h2 s hs

include hh hc in
theorem rep_face {u : Cell lam kap S → ℝ} (hu : IsRep (cellL lam q) (cellC kap) (real S.C) u) :
    ∃ t, 0 < u t ∧ (∀ s, u s ≠ 0 → Le s.1 t.1) ∧
      (∑ s, u s • cellPt lam kap S c s) ∈ face (supp t.1) := by
  obtain ⟨t, ht, htop⟩ := exists_top _ _ _ hu
  refine ⟨t, ht, htop, ?_⟩
  have e : (∑ s, u s • cellPt lam kap S c s) =
      ∑ s ∈ univ.filter (fun s => u s ≠ 0), u s • cellPt lam kap S c s := by
    refine (sum_subset (subset_univ _) fun s _ hs => ?_).symm
    have h0 : u s = 0 := by_contra fun e => hs (mem_filter.2 ⟨mem_univ _, e⟩)
    rw [h0, zero_smul]
  rw [e]
  refine (convex_face _).sum_mem (fun s _ => hu.1 s) ?_ fun s hs => ?_
  · rw [← hu.2.1]
    exact sum_subset (subset_univ _) fun s _ hs =>
      by_contra fun e => hs (mem_filter.2 ⟨mem_univ _, e⟩)
  · exact face_mono (supp_mono (htop s (mem_filter.1 hs).2))
      (cellPt_face lam kap S c hh hc s).1

theorem lin_extend {W : Type} [Fintype W] {j : Cell lam kap S → W} (hj : Function.Injective j)
    (a : W → T → ℝ) (haj : ∀ s, a (j s) = cellPt lam kap S c s) (u : Cell lam kap S → ℝ) :
    lin a (Function.extend j u 0) = ∑ s, u s • cellPt lam kap S c s := by
  refine (sum_extend hj u (fun w r => r • a w) fun _ => zero_smul _ _).trans ?_
  exact sum_congr rfl fun s _ => by rw [haj]

include hh hc in
theorem extend_mem {W : Type} [Fintype W] {j : Cell lam kap S → W} (hj : Function.Injective j)
    {u : Cell lam kap S → ℝ} (hu : IsRep (cellL lam q) (cellC kap) (real S.C) u) :
    Function.extend j u 0 ∈ real (cplx lam kap S c j) := by
  obtain ⟨t, ht, htop, -⟩ := rep_face lam kap S c hh hc hu
  set D := univ.filter fun s => u s ≠ 0 with hD
  have hDc : D ∈ chains lam kap S c := by
    refine mem_filter.2 ⟨mem_univ _, fun a ha b hb =>
      hu.2.2 a b (mem_filter.1 ha).2 (mem_filter.1 hb).2, supp t.1,
      (cellPt_face lam kap S c hh hc t).2, fun s hs => ?_⟩
    exact face_mono (supp_mono (htop s (mem_filter.1 hs).2))
      (cellPt_face lam kap S c hh hc s).1
  refine mem_real.2 ⟨D.image j, mem_image_of_mem _ hDc, fun w => ?_, ?_, fun w hw => ?_⟩
  · by_cases hw : ∃ s, j s = w
    · obtain ⟨s, rfl⟩ := hw
      rw [hj.extend_apply]
      exact hu.1 s
    · rw [Function.extend_apply' _ _ _ hw]
      exact le_rfl
  · exact (sum_extend hj u (fun _ r => r) fun _ => rfl).trans hu.2.1
  · obtain ⟨s, rfl, hs⟩ := extend_ne_zero hj hw
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hs⟩)

theorem exists_extend {W : Type} [Fintype W] {j : Cell lam kap S → W} (hj : Function.Injective j)
    {z : W → ℝ} (hz : z ∈ real (cplx lam kap S c j)) :
    ∃ u, IsRep (cellL lam q) (cellC kap) (real S.C) u ∧ z = Function.extend j u 0 := by
  obtain ⟨B, hB, hzB⟩ := mem_real.1 hz
  obtain ⟨D, hD, rfl⟩ := mem_image.1 hB
  obtain ⟨-, h1, -⟩ := mem_filter.1 hD
  have e : z = Function.extend j (fun s => z (j s)) 0 := by
    funext w
    by_cases hw : ∃ s, j s = w
    · obtain ⟨s, rfl⟩ := hw
      rw [hj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hw]
      refine by_contra fun h0 => hw ?_
      obtain ⟨s, -, hs⟩ := mem_image.1 (hzB.2.2 w h0)
      exact ⟨s, hs⟩
  have mem : ∀ s, z (j s) ≠ 0 → s ∈ D := by
    intro s hs
    obtain ⟨s', hs', e'⟩ := mem_image.1 (hzB.2.2 _ hs)
    rwa [← hj e']
  refine ⟨fun s => z (j s), ⟨fun s => hzB.1 _, ?_, fun a b ha hb => h1 a (mem a ha) b (mem b hb)⟩,
    e⟩
  refine (sum_extend hj (fun s => z (j s)) (fun _ r => r) fun _ => rfl).symm.trans ?_
  rw [← e]
  exact hzB.2.1

include hh hc in
theorem cplx_bijOn {W : Type} [Fintype W] {j : Cell lam kap S → W} (hj : Function.Injective j)
    (a : W → T → ℝ) (haj : ∀ s, a (j s) = cellPt lam kap S c s) :
    Set.BijOn (lin a) (real (cplx lam kap S c j)) (real S.C) := by
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun x hx => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := exists_extend lam kap S c hj hz
    rw [lin_extend lam kap S c hj a haj]
    obtain ⟨t, -, -, hP⟩ := rep_face lam kap S c hh hc hu
    exact mem_real.2 ⟨_, (cellPt_face lam kap S c hh hc t).2, hP⟩
  · obtain ⟨u, hu, rfl⟩ := exists_extend lam kap S c hj hz
    obtain ⟨u', hu', rfl⟩ := exists_extend lam kap S c hj hz'
    rw [lin_extend lam kap S c hj a haj, lin_extend lam kap S c hj a haj] at e
    rw [rep_unique (cellL lam q) (cellC kap) (real S.C) (cellReps lam kap S c hh hc) u u' hu hu' e]
  · obtain ⟨u, hu, -, hP⟩ := exists_rep (cellL lam q) (cellC kap) (real S.C)
      (cellReps lam kap S c hh hc) (sign_closed lam kap) (real_bounded) x hx
    refine ⟨_, extend_mem lam kap S c hh hc hj hu, ?_⟩
    rw [lin_extend lam kap S c hj a haj]
    exact hP

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout
end
