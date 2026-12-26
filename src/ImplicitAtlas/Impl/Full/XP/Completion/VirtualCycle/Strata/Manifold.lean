import Mathlib
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance

/-!
# Charts of manifolds with boundary and invariance of domain

Tools for Pardon Lemma 6.1.5: dimension and boundary are intrinsic (by invariance of domain),
charts restrict to closed subsets cut out by an inducing coordinate map, and half-balls can be
rescaled to the whole model.
-/

noncomputable section

open Set Topology Function

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.MC.SameDimensionOpen (isOpen_image_of_injOn)

/-- Coordinates of `ℝ^m`. -/
abbrev coords (m : ℕ) : VFC.Rn m ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ

/-- Coordinates of the half-space, the half-line coordinate first. -/
def halfCoord (m : ℕ) (x : Set.Ici (0 : ℝ) × VFC.Rn m) : Fin (m + 1) → ℝ :=
  Fin.cons x.1.val (coords m x.2)

theorem halfCoord_zero (m : ℕ) (x : Set.Ici (0 : ℝ) × VFC.Rn m) : halfCoord m x 0 = x.1.val := rfl

theorem continuous_halfCoord (m : ℕ) : Continuous (halfCoord m) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [halfCoord, Fin.cons_zero]
    exact continuous_subtype_val.comp continuous_fst
  · simp only [halfCoord, Fin.cons_succ]
    exact (continuous_apply j).comp ((coords m).continuous.comp continuous_snd)

theorem halfCoord_injective (m : ℕ) : Injective (halfCoord m) := by
  intro a b h
  have h12 := Fin.cons_injective2 h
  exact Prod.ext (Subtype.ext h12.1) ((coords m).injective h12.2)

theorem open_update {n : ℕ} {T : Set (Fin n → ℝ)} (hT : IsOpen T) {x : Fin n → ℝ} (hx : x ∈ T)
    (i : Fin n) : ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → Function.update x i (x i + t) ∈ T := by
  have hc : Continuous fun t : ℝ => Function.update x i (x i + t) :=
    continuous_const.update i (continuous_const.add continuous_id)
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hT.preimage hc) 0 (by simpa using hx)
  exact ⟨ε, hε, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩

/-- An open set of `ℝ^n` inside a closed half-space does not meet the bounding hyperplane. -/
theorem open_pos {n : ℕ} {T : Set (Fin n → ℝ)} (hT : IsOpen T) (i : Fin n)
    (hnn : ∀ y ∈ T, 0 ≤ y i) {x : Fin n → ℝ} (hx : x ∈ T) (h0 : x i = 0) : False := by
  obtain ⟨ε, hε, h⟩ := open_update hT hx i
  have hmem := h (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
  have := hnn _ hmem
  rw [Function.update_self, h0] at this
  linarith

/-- No injective continuous map from a nonempty open set of `ℝ^k` to `ℝ^n` when `k > n`. -/
theorem le_of_injOn {k n : ℕ} {W : Set (Fin k → ℝ)} (hW : IsOpen W) (hne : W.Nonempty)
    (g : (Fin k → ℝ) → (Fin n → ℝ)) (hg : ContinuousOn g W) (hinj : InjOn g W) : k ≤ n := by
  by_contra h
  push_neg at h
  let ι : (Fin n → ℝ) → (Fin k → ℝ) := fun v i => if hi : (i : ℕ) < n then v ⟨i, hi⟩ else 0
  have hι : Continuous ι := by
    refine continuous_pi fun i => ?_
    by_cases hi : (i : ℕ) < n
    · simp only [ι, dif_pos hi]
      exact continuous_apply _
    · simp only [ι, dif_neg hi]
      exact continuous_const
  have hιinj : Injective ι := by
    intro a b hab
    funext j
    have := congrFun hab ⟨j, j.isLt.trans h⟩
    simpa [ι, j.isLt] using this
  have ho := isOpen_image_of_injOn hW (ι ∘ g) (hι.comp_continuousOn hg) (hιinj.comp_injOn hinj)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hu⟩ := open_update ho (mem_image_of_mem _ hx) ⟨n, h⟩
  obtain ⟨y, -, hy⟩ := hu (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have h1 := congrFun hy ⟨n, h⟩
  rw [Function.update_self] at h1
  simp only [Function.comp_apply, ι, lt_irrefl, dif_neg, not_false_eq_true, zero_add] at h1
  linarith

/-- An interior chart transports injective continuous maps to Euclidean ones; the image of the
chart domain is open when the dimensions agree. -/
theorem chart_open {Z : Type} [TopologicalSpace Z] {k : ℕ} (c : PartialHomeomorph Z (VFC.Rn k))
    {N : Set Z} (hN : IsOpen N) (h : Z → (Fin k → ℝ)) (hc : ContinuousOn h N) (hi : InjOn h N) :
    IsOpen (h '' (N ∩ c.source)) := by
  let τ := (coords k).symm
  let W : Set (Fin k → ℝ) := τ ⁻¹' (c.target ∩ c.symm ⁻¹' N)
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm hN).preimage τ.continuous
  have hg : ContinuousOn (fun x => h (c.symm (τ x))) W :=
    hc.comp (c.continuousOn_symm.comp τ.continuous.continuousOn fun x hx => hx.1) fun x hx => hx.2
  have hinj : InjOn (fun x => h (c.symm (τ x))) W := by
    intro a ha b hb hab
    exact τ.injective (c.symm.injOn ha.1 hb.1 (hi ha.2 hb.2 hab))
  have e : (fun x => h (c.symm (τ x))) '' W = h '' (N ∩ c.source) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c.symm (τ x), ⟨hx.2, c.map_target hx.1⟩, rfl⟩
    · rintro ⟨z, ⟨hzN, hzs⟩, rfl⟩
      have h1 : τ (τ.symm (c z)) = c z := τ.apply_symm_apply _
      refine ⟨τ.symm (c z), ⟨?_, ?_⟩, ?_⟩
      · rw [h1]; exact c.map_source hzs
      · show c.symm (τ (τ.symm (c z))) ∈ N
        rw [h1, c.left_inv hzs]; exact hzN
      · show h (c.symm (τ (τ.symm (c z)))) = h z
        rw [h1, c.left_inv hzs]
  rw [← e]
  exact isOpen_image_of_injOn hW _ hg hinj

theorem chart_dim {Z : Type} [TopologicalSpace Z] {k n : ℕ} (c : PartialHomeomorph Z (VFC.Rn k))
    {p : Z} (hp : p ∈ c.source) {N : Set Z} (hN : IsOpen N) (hpN : p ∈ N) (h : Z → (Fin n → ℝ))
    (hc : ContinuousOn h N) (hi : InjOn h N) : k ≤ n := by
  let τ := (coords k).symm
  let W : Set (Fin k → ℝ) := τ ⁻¹' (c.target ∩ c.symm ⁻¹' N)
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm hN).preimage τ.continuous
  have h1 : τ (τ.symm (c p)) = c p := τ.apply_symm_apply _
  have hne : W.Nonempty := by
    refine ⟨τ.symm (c p), ?_, ?_⟩
    · rw [h1]; exact c.map_source hp
    · show c.symm (τ (τ.symm (c p))) ∈ N
      rw [h1, c.left_inv hp]; exact hpN
  refine le_of_injOn hW hne (fun x => h (c.symm (τ x)))
    (hc.comp (c.continuousOn_symm.comp τ.continuous.continuousOn fun x hx => hx.1)
      fun x hx => hx.2) ?_
  intro a ha b hb hab
  exact τ.injective (c.symm.injOn ha.1 hb.1 (hi ha.2 hb.2 hab))

/-- A chart of `M` restricts to a chart of a subset `B` which, inside the chart domain, is cut out
by the range of an inducing coordinate map `ι`. -/
theorem exists_subChart {M N N' : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace N'] (e : PartialHomeomorph M N) (B : Set M) (ι : N' → N) (hι : IsInducing ι)
    (hinj : Injective ι) (h : ∀ z ∈ e.source, z ∈ B ↔ e z ∈ range ι) (p : ↥B)
    (hp : p.val ∈ e.source) :
    ∃ e' : PartialHomeomorph ↥B N', e'.source = Subtype.val ⁻¹' e.source ∧
      ∀ z : ↥B, z.val ∈ e.source → ι (e' z) = e z.val := by
  classical
  have hw0 : ∃ w, ι w = e p.val := (h p.val hp).1 p.prop
  let f : ↥B → N' := fun z => if hz : ∃ w, ι w = e z.val then hz.choose else hw0.choose
  have hf : ∀ z : ↥B, z.val ∈ e.source → ι (f z) = e z.val := by
    intro z hz
    have hz' : ∃ w, ι w = e z.val := (h z.val hz).1 z.prop
    simp only [f, dif_pos hz']
    exact hz'.choose_spec
  have hmem : ∀ w, ι w ∈ e.target → e.symm (ι w) ∈ B := by
    intro w hw
    refine (h _ (e.map_target hw)).2 ?_
    rw [e.right_inv hw]
    exact mem_range_self w
  let g : N' → ↥B := fun w => if hw : ι w ∈ e.target then ⟨e.symm (ι w), hmem w hw⟩ else p
  have hg : ∀ w, ι w ∈ e.target → (g w).val = e.symm (ι w) := by
    intro w hw
    simp only [g, dif_pos hw]
  refine ⟨{ toFun := f
            invFun := g
            source := Subtype.val ⁻¹' e.source
            target := ι ⁻¹' e.target
            map_source' := fun z hz => by
              show ι (f z) ∈ e.target
              rw [hf z hz]; exact e.map_source hz
            map_target' := fun w hw => by
              show (g w).val ∈ e.source
              rw [hg w hw]; exact e.map_target hw
            left_inv' := fun z hz => by
              have h1 : ι (f z) ∈ e.target := by rw [hf z hz]; exact e.map_source hz
              apply Subtype.ext
              rw [hg _ h1, hf z hz]
              exact e.left_inv hz
            right_inv' := fun w hw => by
              have h1 : (g w).val ∈ e.source := by rw [hg w hw]; exact e.map_target hw
              apply hinj
              rw [hf _ h1, hg w hw]
              exact e.right_inv hw
            open_source := e.open_source.preimage continuous_subtype_val
            open_target := e.open_target.preimage hι.continuous
            continuousOn_toFun := by
              refine (hι.continuousOn_iff).2 ?_
              have hc : ContinuousOn (fun z : ↥B => e z.val) (Subtype.val ⁻¹' e.source) :=
                e.continuousOn.comp continuous_subtype_val.continuousOn fun z hz => hz
              exact hc.congr fun z hz => hf z hz
            continuousOn_invFun := by
              refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
              have hc : ContinuousOn (fun w => e.symm (ι w)) (ι ⁻¹' e.target) :=
                e.continuousOn_symm.comp hι.continuous.continuousOn fun w hw => hw
              exact hc.congr fun w hw => hg w hw }, rfl, hf⟩

/-- The inclusion of the bounding hyperplane. -/
def bdIncl (m : ℕ) (w : VFC.Rn m) : Set.Ici (0 : ℝ) × VFC.Rn m := (⟨0, le_refl (0 : ℝ)⟩, w)

theorem continuous_bdIncl (m : ℕ) : Continuous (bdIncl m) :=
  continuous_const.prod_mk continuous_id

theorem isInducing_bdIncl (m : ℕ) : IsInducing (bdIncl m) :=
  IsInducing.of_comp (continuous_bdIncl m) continuous_snd IsInducing.id

theorem bdIncl_injective (m : ℕ) : Injective (bdIncl m) := fun _ _ h => congrArg Prod.snd h

theorem mem_range_bdIncl (m : ℕ) (x : Set.Ici (0 : ℝ) × VFC.Rn m) :
    x ∈ range (bdIncl m) ↔ x.1.val = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rfl
  · intro h
    exact ⟨x.2, Prod.ext (Subtype.ext h.symm) rfl⟩

/-- A boundary chart induces a chart of the boundary. -/
theorem exists_bdChart {M : Type} [TopologicalSpace M] {B : Set M} {m : ℕ}
    (e : PartialHomeomorph M (Set.Ici (0 : ℝ) × VFC.Rn m))
    (he : ∀ z ∈ e.source, z ∈ B ↔ (e z).1.val = 0) (p : ↥B) (hp : p.val ∈ e.source) :
    ∃ b : PartialHomeomorph ↥B (VFC.Rn m), b.source = Subtype.val ⁻¹' e.source ∧
      ∀ z : ↥B, z.val ∈ e.source → bdIncl m (b z) = e z.val :=
  exists_subChart e B (bdIncl m) (isInducing_bdIncl m) (bdIncl_injective m)
    (fun z hz => (he z hz).trans (mem_range_bdIncl m _).symm) p hp

/-- Manifolds with boundary pull back along open embeddings. -/
theorem manifold_comp {M M' : Type} [TopologicalSpace M] [TopologicalSpace M'] (f : M' → M)
    (hf : IsOpenEmbedding f) {B : Set M} {k : ℤ} (h : IsTopologicalManifoldWithBoundary B k) :
    IsTopologicalManifoldWithBoundary (f ⁻¹' B) k := by
  refine ⟨h.1.preimage hf.continuous, fun p => ?_⟩
  haveI : Nonempty M' := ⟨p⟩
  rcases h.2 (f p) with ⟨hpB, m, hm, e, hpe, he⟩ | ⟨hpB, m, hm, e, hpe, he⟩
  · exact Or.inl ⟨hpB, m, hm, (hf.toPartialHomeomorph f).trans e, ⟨trivial, hpe⟩,
      fun z hz => he (f z) hz.2⟩
  · exact Or.inr ⟨hpB, m, hm, (hf.toPartialHomeomorph f).trans e, ⟨trivial, hpe⟩,
      fun z hz => he (f z) hz.2⟩

/-- Small positive normal coordinates stay inside an open set of the half-space. -/
theorem half_pos_mem {m : ℕ} {T : Set (Set.Ici (0 : ℝ) × VFC.Rn m)} (hT : IsOpen T)
    (x : Set.Ici (0 : ℝ) × VFC.Rn m) (hx : x ∈ T) (h0 : x.1.val = 0) :
    ∃ (t : ℝ) (ht : 0 < t), ((⟨t, ht.le⟩ : Set.Ici (0 : ℝ)), x.2) ∈ T := by
  let f : ℝ → Set.Ici (0 : ℝ) × VFC.Rn m := fun t => (⟨max t 0, le_max_right t 0⟩, x.2)
  have hc : Continuous f :=
    ((continuous_id.max continuous_const).subtype_mk _).prod_mk continuous_const
  have h00 : f 0 = x :=
    Prod.ext (Subtype.ext (show max (0 : ℝ) 0 = x.1.val by rw [h0]; exact max_self 0)) rfl
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hT.preimage hc) 0 (show f 0 ∈ T by rw [h00]; exact hx)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have h1 : f (ε / 2) ∈ T :=
    h (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  have h2 : f (ε / 2) = ((⟨ε / 2, (half_pos hε).le⟩ : Set.Ici (0 : ℝ)), x.2) :=
    Prod.ext (Subtype.ext (max_eq_left (half_pos hε).le)) rfl
  rwa [h2] at h1

/-- The boundary of a manifold-with-boundary structure on the half-space is the bounding
hyperplane (invariance of domain). -/
theorem halfSpace_boundary {m : ℕ} {B : Set (Set.Ici (0 : ℝ) × VFC.Rn m)}
    (h : IsTopologicalManifoldWithBoundary B ((m : ℤ) + 1)) (x : Set.Ici (0 : ℝ) × VFC.Rn m) :
    x ∈ B ↔ x.1.val = 0 := by
  constructor
  · intro hx
    rcases h.2 x with ⟨hxB, _⟩ | ⟨_, m', hm', e, hxe, he⟩
    · exact absurd hx hxB
    have hm : m' = m := by omega
    subst hm
    by_contra h0
    have hpos : 0 < x.1.val := lt_of_le_of_ne x.1.property (Ne.symm h0)
    let pt : (Fin (m' + 1) → ℝ) → Set.Ici (0 : ℝ) × VFC.Rn m' := fun v =>
      (⟨max (v 0) 0, le_max_right (v 0) 0⟩, (coords m').symm (Fin.tail v))
    have hpt : Continuous pt :=
      (((continuous_apply 0).max continuous_const).subtype_mk _).prod_mk
        ((coords m').symm.continuous.comp (continuous_pi fun j => continuous_apply _))
    have hptx : pt (halfCoord m' x) = x := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · exact max_eq_left x.1.property
      · have ht : Fin.tail (halfCoord m' x) = coords m' x.2 := Fin.tail_cons _ _
        show (coords m').symm (Fin.tail (halfCoord m' x)) = x.2
        rw [ht]
        exact (coords m').symm_apply_apply _
    let W : Set (Fin (m' + 1) → ℝ) := {v | 0 < v 0} ∩ pt ⁻¹' e.source
    have hW : IsOpen W :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter (e.open_source.preimage hpt)
    let g : (Fin (m' + 1) → ℝ) → (Fin (m' + 1) → ℝ) := fun v => halfCoord m' (e (pt v))
    have hg : ContinuousOn g W :=
      (continuous_halfCoord m').comp_continuousOn
        (e.continuousOn.comp hpt.continuousOn fun v hv => hv.2)
    have hinj : InjOn g W := by
      intro a ha b hb hab
      have h1 : pt a = pt b := e.injOn ha.2 hb.2 (halfCoord_injective m' hab)
      have h2 : max (a 0) 0 = max (b 0) 0 := congrArg (fun q => q.1.val) h1
      rw [max_eq_left (le_of_lt ha.1), max_eq_left (le_of_lt hb.1)] at h2
      have h3 : Fin.tail a = Fin.tail b := (coords m').symm.injective (congrArg Prod.snd h1)
      calc a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
        _ = Fin.cons (b 0) (Fin.tail b) := by rw [h2, h3]
        _ = b := Fin.cons_self_tail b
    have hxW : halfCoord m' x ∈ W := ⟨hpos, show pt (halfCoord m' x) ∈ e.source by rw [hptx]; exact hxe⟩
    refine open_pos (isOpen_image_of_injOn hW g hg hinj) 0 (fun y hy => ?_) (mem_image_of_mem g hxW) ?_
    · obtain ⟨v, -, rfl⟩ := hy
      exact (e (pt v)).1.property
    · show (e (pt (halfCoord m' x))).1.val = 0
      rw [hptx]
      exact (he x hxe).1 hx
  · intro h0
    rcases h.2 x with ⟨_, m', hm', e, hxe, _⟩ | ⟨hxB, _⟩
    swap
    · exact hxB
    have hm : m' = m + 1 := by omega
    subst hm
    have ho := chart_open e isOpen_univ (halfCoord m) (continuous_halfCoord m).continuousOn
      (halfCoord_injective m).injOn
    refine (open_pos ho 0 (fun y hy => ?_) (mem_image_of_mem _ ⟨mem_univ x, hxe⟩) h0).elim
    obtain ⟨z, -, rfl⟩ := hy
    exact z.1.property

/-- A partial homeomorphism inverse precomposed with an open embedding into its target. -/
theorem symm_comp_isOpenEmbedding {C N : Type} [TopologicalSpace C] [TopologicalSpace N]
    (c : PartialHomeomorph C N) (ψ : N → N) (hψ : IsOpenEmbedding ψ) (h : range ψ ⊆ c.target) :
    IsOpenEmbedding (fun w => c.symm (ψ w)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact c.continuousOn_symm.comp_continuous hψ.continuous fun w => h ⟨w, rfl⟩
  · intro a b hab
    exact hψ.injective (c.symm.injOn (h ⟨a, rfl⟩) (h ⟨b, rfl⟩) hab)
  · intro U hU
    have e : (fun w => c.symm (ψ w)) '' U = c.symm '' (ψ '' U) := (image_image _ _ _).symm
    rw [e]
    exact c.symm.isOpen_image_of_subset_source (hψ.isOpenMap U hU)
      ((image_subset_range _ _).trans h)

/-- A neighbourhood of a point of `ℝ^k` contains an open copy of `ℝ^k` centred there. -/
theorem exists_ballEmb {k : ℕ} {T : Set (VFC.Rn k)} (hT : IsOpen T) {x : VFC.Rn k} (hx : x ∈ T) :
    ∃ ψ : VFC.Rn k → VFC.Rn k, IsOpenEmbedding ψ ∧ ψ 0 = x ∧ range ψ ⊆ T := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT x hx
  let u := PartialHomeomorph.univBall x r
  have hs : u.source = univ := PartialHomeomorph.univBall_source x r
  have ht : u.target = Metric.ball x r := PartialHomeomorph.univBall_target x hr
  have hr' : range u ⊆ Metric.ball x r := by
    rintro _ ⟨w, rfl⟩
    rw [← ht]
    exact u.map_source (by rw [hs]; trivial)
  refine ⟨u, ?_, PartialHomeomorph.univBall_apply_zero x r, hr'.trans hball⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_iff_continuousOn_univ.2 (hs ▸ u.continuousOn)
  · intro a b hab
    exact u.injOn (by rw [hs]; trivial) (by rw [hs]; trivial) hab
  · intro U hU
    exact u.isOpen_image_of_subset_source hU (by rw [hs]; exact subset_univ U)

/-- The half-line shrunk onto `[0, r)`. -/
def shrinkLine (r : ℝ) (hr : 0 < r) : PartialHomeomorph (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) where
  toFun t := ⟨r * t.val / (1 + t.val), by
    have h0 : (0 : ℝ) ≤ t.val := t.property
    exact div_nonneg (mul_nonneg hr.le h0) (by linarith)⟩
  invFun s := ⟨max (s.val / (r - s.val)) 0,
    Set.mem_Ici.2 (le_max_right (s.val / (r - s.val)) (0 : ℝ))⟩
  source := univ
  target := {s | s.val < r}
  map_source' t _ := by
    have h0 : (0 : ℝ) ≤ t.val := t.property
    show r * t.val / (1 + t.val) < r
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  map_target' _ _ := trivial
  left_inv' t _ := by
    have h0 : (0 : ℝ) ≤ t.val := t.property
    have h1 : (1 : ℝ) + t.val ≠ 0 := by positivity
    apply Subtype.ext
    show max (r * t.val / (1 + t.val) / (r - r * t.val / (1 + t.val))) 0 = t.val
    have h2 : r - r * t.val / (1 + t.val) = r / (1 + t.val) := by
      field_simp
      ring
    have h3 : r * t.val / (1 + t.val) / (r / (1 + t.val)) = t.val := by
      rw [div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ hr.ne']
    rw [h2, h3]
    exact max_eq_left h0
  right_inv' s hs := by
    have h0 : (0 : ℝ) ≤ s.val := s.property
    have h1 : 0 < r - s.val := sub_pos.2 hs
    apply Subtype.ext
    show r * max (s.val / (r - s.val)) 0 / (1 + max (s.val / (r - s.val)) 0) = s.val
    rw [max_eq_left (div_nonneg h0 h1.le)]
    have h3 : r - s.val ≠ 0 := h1.ne'
    have h2 : 1 + s.val / (r - s.val) = r / (r - s.val) := by
      rw [eq_div_iff h3, add_mul, div_mul_cancel₀ _ h3]
      ring
    rw [h2, mul_div_assoc', div_div_div_cancel_right₀ h3, mul_div_cancel_left₀ _ hr.ne']
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_subtype_val continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine (continuous_const.mul continuous_subtype_val).div
      (continuous_const.add continuous_subtype_val) fun t => ?_
    have h0 : (0 : ℝ) ≤ t.val := t.property
    positivity
  continuousOn_invFun := by
    refine (IsInducing.subtypeVal.continuousOn_iff).2 ?_
    have hmax : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
    refine hmax.comp_continuousOn ?_
    exact continuous_subtype_val.continuousOn.div
      (continuous_const.sub continuous_subtype_val).continuousOn fun s hs => (sub_pos.2 hs).ne'

/-- A neighbourhood of a boundary point of the half-space contains an open copy of the
half-space matching the bounding hyperplanes. -/
theorem exists_halfEmb {k : ℕ} {T : Set (Set.Ici (0 : ℝ) × VFC.Rn k)} (hT : IsOpen T)
    (x0 : VFC.Rn k) (hx : bdIncl k x0 ∈ T) :
    ∃ ψ : Set.Ici (0 : ℝ) × VFC.Rn k → Set.Ici (0 : ℝ) × VFC.Rn k, IsOpenEmbedding ψ ∧
      ψ (bdIncl k 0) = bdIncl k x0 ∧ range ψ ⊆ T ∧ ∀ w, (ψ w).1.val = 0 ↔ w.1.val = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT _ hx
  let a := shrinkLine r hr
  have ha : IsOpenEmbedding a := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_iff_continuousOn_univ.2 a.continuousOn
    · intro s t hst
      exact a.injOn (mem_univ s) (mem_univ t) hst
    · intro U hU
      exact a.isOpen_image_of_subset_source hU (subset_univ U)
  obtain ⟨b, hb, hb0, hbr⟩ := exists_ballEmb (Metric.isOpen_ball (x := x0) (ε := r))
    (Metric.mem_ball_self hr)
  have hv : ∀ t : Set.Ici (0 : ℝ), (a t).val = r * t.val / (1 + t.val) := fun _ => rfl
  refine ⟨Prod.map a b, ha.prodMap hb, ?_, ?_, ?_⟩
  · refine Prod.ext (Subtype.ext ?_) hb0
    show r * (0 : ℝ) / (1 + 0) = 0
    simp
  · rintro _ ⟨⟨t, v⟩, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · show dist (a t).val (0 : ℝ) < r
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (a t).property]
      exact a.map_source (mem_univ t)
    · exact Metric.mem_ball.1 (hbr ⟨v, rfl⟩)
  · intro w
    have h0 : (0 : ℝ) ≤ w.1.val := w.1.property
    show r * w.1.val / (1 + w.1.val) = 0 ↔ w.1.val = 0
    rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact absurd h hr.ne'
      · exact h
      · linarith
    · intro h
      exact Or.inl (Or.inr h)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

end
