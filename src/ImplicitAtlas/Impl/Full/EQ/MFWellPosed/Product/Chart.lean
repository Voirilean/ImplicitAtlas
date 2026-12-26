import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.PL

/-!
# Ball charts in cube coordinates

General facts about the ball charts of `ManifoldFaces`: the inverse of a chart, the open cube,
PL pieces, and invariance of the dimension of ball charts of a PL manifold.
-/

noncomputable section

open Set Filter Topology Metric

namespace ImplicitAtlas.Full.EQ.MFWellPosed.Product

open Classical

/-! ### The open cube -/

/-- The open unit cube. -/
def openCube (k : ℕ) : Set (Euc k) := Set.univ.pi fun _ => Set.Ioo (0 : ℝ) 1

theorem isOpen_openCube (k : ℕ) : IsOpen (openCube k) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

theorem convex_openCube (k : ℕ) : Convex ℝ (openCube k) := convex_pi fun _ _ => convex_Ioo _ _

theorem openCube_subset_cube (k : ℕ) : openCube k ⊆ cube k := fun _ hy =>
  ⟨fun i => (hy i (mem_univ i)).1.le, fun i => (hy i (mem_univ i)).2.le⟩

theorem half_mem_openCube (k : ℕ) : (fun _ => (1 / 2 : ℝ)) ∈ openCube k := fun _ _ => by
  norm_num

theorem cube_eq_pi (k : ℕ) : cube k = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 :=
  (Set.pi_univ_Icc _ _).symm

theorem closure_openCube (k : ℕ) : closure (openCube k) = cube k := by
  rw [openCube, closure_pi_set, cube_eq_pi]
  exact Set.pi_congr rfl fun _ _ => closure_Ioo zero_ne_one

theorem interior_cube (k : ℕ) : interior (cube k) = openCube k := by
  rw [cube_eq_pi, interior_pi_set finite_univ]
  exact Set.pi_congr rfl fun _ _ => interior_Icc

theorem open_subset_openCube {k : ℕ} {W : Set (Euc k)} (hW : IsOpen W) (h : W ⊆ cube k) :
    W ⊆ openCube k := by
  rw [← interior_cube]
  exact interior_maximal h hW

/-- A relative neighbourhood of a point of the cube contains an open piece of the open cube. -/
theorem exists_open_sub_openCube {k : ℕ} {y : Euc k} (hy : y ∈ cube k) {T : Set (Euc k)}
    (hT : T ∈ 𝓝[cube k] y) :
    ∃ W : Set (Euc k), IsOpen W ∧ W.Nonempty ∧ W ⊆ openCube k ∧ W ⊆ T := by
  obtain ⟨O, hO, hyO, hsub⟩ := mem_nhdsWithin.1 hT
  rw [← closure_openCube] at hy
  obtain ⟨z, hzO, hz⟩ := mem_closure_iff.1 hy O hO hyO
  exact ⟨O ∩ openCube k, hO.inter (isOpen_openCube k), ⟨z, hzO, hz⟩, inter_subset_right,
    fun w hw => hsub ⟨hw.1, openCube_subset_cube k hw.2⟩⟩

theorem isCompactPolyhedron_cube (k : ℕ) : IsCompactPolyhedron (cube k) := by
  classical
  have hfin : (Set.univ.pi fun _ : Fin k => ({0, 1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ => (Set.finite_singleton (1 : ℝ)).insert 0
  refine ⟨{hfin.toFinset}, ?_⟩
  rw [Finset.set_biUnion_singleton, Set.Finite.coe_toFinset, convexHull_pi, cube_eq_pi]
  refine Set.pi_congr rfl fun _ _ => ?_
  rw [convexHull_pair, segment_eq_Icc zero_le_one]

/-! ### The inverse of a ball chart -/

section Inv

variable {N : ℕ} {A : Set (Euc N)}

/-- The inverse of a ball chart, as a total function. -/
def cinv (c : BallChart A) (y : Euc c.k) : Euc N :=
  if h : y ∈ cube c.k then (c.toCube.toEquiv.symm ⟨y, h⟩).1 else 0

theorem cinv_of_mem (c : BallChart A) {y : Euc c.k} (h : y ∈ cube c.k) :
    cinv c y = (c.toCube.toEquiv.symm ⟨y, h⟩).1 := dif_pos h

theorem cinv_mem_dom (c : BallChart A) {y : Euc c.k} (h : y ∈ cube c.k) : cinv c y ∈ c.dom := by
  rw [cinv_of_mem c h]
  exact Subtype.coe_prop _

theorem cmap_of_mem (c : BallChart A) {x : Euc N} (h : x ∈ c.dom) :
    c.map x = (c.toCube.toEquiv ⟨x, h⟩).1 := dif_pos h

theorem cmap_mem_cube (c : BallChart A) {x : Euc N} (h : x ∈ c.dom) : c.map x ∈ cube c.k := by
  rw [cmap_of_mem c h]
  exact Subtype.coe_prop _

theorem cmap_cinv (c : BallChart A) {y : Euc c.k} (h : y ∈ cube c.k) : c.map (cinv c y) = y := by
  rw [cmap_of_mem c (cinv_mem_dom c h)]
  have e : (⟨cinv c y, cinv_mem_dom c h⟩ : c.dom) = c.toCube.toEquiv.symm ⟨y, h⟩ :=
    Subtype.ext (cinv_of_mem c h)
  rw [e, Equiv.apply_symm_apply]

theorem cinv_cmap (c : BallChart A) {x : Euc N} (h : x ∈ c.dom) : cinv c (c.map x) = x := by
  rw [cinv_of_mem c (cmap_mem_cube c h)]
  have e : (⟨c.map x, cmap_mem_cube c h⟩ : cube c.k) = c.toCube.toEquiv ⟨x, h⟩ :=
    Subtype.ext (cmap_of_mem c h)
  rw [e, Equiv.symm_apply_apply]

theorem cmap_injOn (c : BallChart A) : InjOn c.map c.dom := fun x hx x' hx' h => by
  rw [← cinv_cmap c hx, h, cinv_cmap c hx']

theorem cinv_injOn (c : BallChart A) : InjOn (cinv c) (cube c.k) := fun y hy y' hy' h => by
  rw [← cmap_cinv c hy, h, cmap_cinv c hy']

theorem pl_cmap (c : BallChart A) :
    IsPLMap (Subtype.val : c.dom → Euc N) (fun x => c.map x.1) := by
  have h : (fun x : c.dom => c.map x.1) = fun x => (c.toCube.toEquiv x).1 :=
    funext fun x => cmap_of_mem c x.2
  rw [h]
  exact c.toCube.pl

theorem pl_cinv (c : BallChart A) :
    IsPLMap (Subtype.val : cube c.k → Euc c.k) (fun y => cinv c y.1) := by
  have h : (fun y : cube c.k => cinv c y.1) = fun y => (c.toCube.toEquiv.symm y).1 :=
    funext fun y => cinv_of_mem c y.2
  rw [h]
  exact c.toCube.pl_symm

theorem continuousOn_cmap (c : BallChart A) : ContinuousOn c.map c.dom := by
  rw [continuousOn_iff_continuous_restrict]
  exact PL.IsPLMap.continuous_induced (pl_cmap c)

theorem continuousOn_cinv (c : BallChart A) : ContinuousOn (cinv c) (cube c.k) := by
  rw [continuousOn_iff_continuous_restrict]
  exact PL.IsPLMap.continuous_induced (pl_cinv c)

/-- The points of the open cube carried into an open set form an open set. -/
theorem isOpen_openCube_cinv (c : BallChart A) {Ω : Set (Euc N)} (hΩ : IsOpen Ω) :
    IsOpen (openCube c.k ∩ cinv c ⁻¹' Ω) :=
  ((continuousOn_cinv c).mono (openCube_subset_cube _)).isOpen_inter_preimage
    (isOpen_openCube _) hΩ

/-- Near a point where the chart domain sees a neighbourhood of the open set, there are points
of the open cube carried into that set. -/
theorem exists_open_cinv (c : BallChart A) {x : Euc N} (hx : x ∈ c.dom) {Ω : Set (Euc N)}
    (hΩ : IsOpen Ω) (hxΩ : x ∈ Ω) :
    ∃ W : Set (Euc c.k), IsOpen W ∧ W.Nonempty ∧ W ⊆ openCube c.k ∧ ∀ y ∈ W, cinv c y ∈ Ω := by
  have hy := cmap_mem_cube c hx
  have hT : cinv c ⁻¹' Ω ∈ 𝓝[cube c.k] c.map x :=
    (continuousOn_cinv c _ hy).preimage_mem_nhdsWithin
      (hΩ.mem_nhds (by rwa [cinv_cmap c hx]))
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_open_sub_openCube hy hT
  exact ⟨W, h1, h2, h3, fun y hy => h4 hy⟩

end Inv

/-! ### PL bookkeeping -/

section PLTools

variable {a b c : ℕ}

theorem pl_mono {D S : Set (Euc a)} (h : S ⊆ D) {f : Euc a → Euc b}
    (hf : IsPLMap (Subtype.val : D → Euc a) (fun x => f x.1)) :
    IsPLMap (Subtype.val : S → Euc a) (fun x => f x.1) := by
  obtain ⟨T, hcov, hT⟩ := hf
  refine ⟨T, ?_, fun σ hσ => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hcov ⟨⟨x.1, h x.2⟩, rfl⟩
  · obtain ⟨L, hL⟩ := hT σ hσ
    exact ⟨L, fun x hx => hL ⟨x.1, h x.2⟩ hx⟩

theorem pl_affine {X : Type*} {e : X → Euc a} {f : X → Euc b} (hf : IsPLMap e f)
    (M : Euc b →ᵃ[ℝ] Euc c) : IsPLMap e (fun x => M (f x)) := by
  obtain ⟨T, hcov, hT⟩ := hf
  refine ⟨T, hcov, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := hT σ hσ
  refine ⟨M.comp L, fun x hx => ?_⟩
  change M (f x) = M (L (e x))
  rw [hL x hx]

theorem pl_comp {S : Set (Euc a)} {D : Set (Euc b)} {f : Euc a → Euc b} {g : Euc b → Euc c}
    (hf : IsPLMap (Subtype.val : S → Euc a) (fun x => f x.1))
    (hg : IsPLMap (Subtype.val : D → Euc b) (fun y => g y.1)) (h : ∀ x ∈ S, f x ∈ D) :
    IsPLMap (Subtype.val : S → Euc a) (fun x => g (f x.1)) :=
  PL.IsPLMap.comp (h := fun x : S => (⟨f x.1, h x.1 x.2⟩ : D)) (e' := Subtype.val)
    (g := fun y : D => g y.1) hf hg

/-- Juxtaposition of coordinates, as a linear map. -/
def appendLin (b c : ℕ) : Euc b × Euc c →ₗ[ℝ] Euc (b + c) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' r p := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

@[simp] theorem appendLin_apply (p : Euc b × Euc c) : appendLin b c p = Fin.append p.1 p.2 := rfl

/-- Juxtaposition of two affine maps. -/
def appendAff (L : Euc a →ᵃ[ℝ] Euc b) (M : Euc a →ᵃ[ℝ] Euc c) : Euc a →ᵃ[ℝ] Euc (b + c) where
  toFun x := Fin.append (L x) (M x)
  linear := (appendLin b c).comp (L.linear.prod M.linear)
  map_vadd' p v := by
    have h1 : L (v + p) = L.linear v + L p := by simpa only [vadd_eq_add] using L.map_vadd p v
    have h2 : M (v + p) = M.linear v + M p := by simpa only [vadd_eq_add] using M.map_vadd p v
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [h1, h2, appendLin]

theorem pl_append {X : Type*} {e : X → Euc a} {f : X → Euc b} {g : X → Euc c}
    (hf : IsPLMap e f) (hg : IsPLMap e g) : IsPLMap e (fun x => Fin.append (f x) (g x)) := by
  obtain ⟨T, hcov, hT⟩ := hf
  obtain ⟨T', hcov', hT'⟩ := hg
  have hC : ∀ p : Finset (Euc a) × Finset (Euc a), ∃ C : Finset (Euc a),
      convexHull ℝ (C : Set (Euc a)) = {x | x ∈ convexHull ℝ (p.1 : Set (Euc a)) ∧
        AffineMap.id ℝ (Euc a) x ∈ convexHull ℝ (p.2 : Set (Euc a))} :=
    fun p => PL.exists_polytope_inter_preimage p.1 p.2 (AffineMap.id ℝ (Euc a))
  choose C hC using hC
  refine ⟨(T ×ˢ T').image C, ?_, fun ρ hρ => ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h1 := hcov (mem_range_self x)
    have h2 := hcov' (mem_range_self x)
    simp only [mem_iUnion] at h1 h2 ⊢
    obtain ⟨σ, hσ, hx⟩ := h1
    obtain ⟨τ, hτ, hx'⟩ := h2
    refine ⟨C (σ, τ), Finset.mem_image.2 ⟨(σ, τ), Finset.mem_product.2 ⟨hσ, hτ⟩, rfl⟩, ?_⟩
    rw [hC]
    exact ⟨hx, hx'⟩
  · obtain ⟨⟨σ, τ⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    have hp' := Finset.mem_product.1 hp
    obtain ⟨L, hL⟩ := hT σ hp'.1
    obtain ⟨M, hM⟩ := hT' τ hp'.2
    refine ⟨appendAff L M, fun x hx => ?_⟩
    rw [hC] at hx
    change Fin.append (f x) (g x) = Fin.append (L (e x)) (M (e x))
    rw [hL x hx.1, hM x hx.2]

/-- A PL map is affine on a nonempty open piece of every nonempty open set of its domain. -/
theorem exists_affine_piece {S : Set (Euc a)} {f : Euc a → Euc b}
    (hf : IsPLMap (Subtype.val : S → Euc a) (fun x => f x.1)) {W : Set (Euc a)} (hW : IsOpen W)
    (hne : W.Nonempty) (hsub : W ⊆ S) :
    ∃ W' : Set (Euc a), IsOpen W' ∧ W'.Nonempty ∧ W' ⊆ W ∧
      ∃ L : Euc a →ᵃ[ℝ] Euc b, EqOn f L W' := by
  obtain ⟨T, hcov, hT⟩ := hf
  have key : ∀ T' : Finset (Finset (Euc a)), ∀ V : Set (Euc a), IsOpen V → V.Nonempty →
      V ⊆ ⋃ σ ∈ T', convexHull ℝ (σ : Set (Euc a)) →
      ∃ σ ∈ T', ∃ V' : Set (Euc a), IsOpen V' ∧ V'.Nonempty ∧ V' ⊆ V ∧
        V' ⊆ convexHull ℝ (σ : Set (Euc a)) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro V _ hne h
      obtain ⟨x, hx⟩ := hne
      simpa using h hx
    | @insert σ T' _ ih =>
      intro V hV hne h
      by_cases h' : V ⊆ convexHull ℝ (σ : Set (Euc a))
      · exact ⟨σ, Finset.mem_insert_self _ _, V, hV, hne, Subset.rfl, h'⟩
      · have hV' : IsOpen (V \ convexHull ℝ (σ : Set (Euc a))) :=
          hV.sdiff (σ.finite_toSet.isCompact_convexHull).isClosed
        have hne' : (V \ convexHull ℝ (σ : Set (Euc a))).Nonempty := Set.nonempty_diff.2 h'
        obtain ⟨τ, hτ, V', h1, h2, h3, h4⟩ := ih _ hV' hne' (fun x hx => by
          have := h hx.1
          rw [Finset.set_biUnion_insert] at this
          exact this.resolve_left hx.2)
        exact ⟨τ, Finset.mem_insert_of_mem hτ, V', h1, h2, h3.trans diff_subset, h4⟩
  have hWcov : W ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc a)) :=
    fun x hx => hcov ⟨⟨x, hsub hx⟩, rfl⟩
  obtain ⟨σ, hσ, V, hV, hne', hVW, hVσ⟩ := key T W hW hne hWcov
  obtain ⟨L, hL⟩ := hT σ hσ
  exact ⟨V, hV, hne', hVW, L, fun x hx => hL ⟨x, hsub (hVW hx)⟩ (hVσ hx)⟩

theorem affine_add (L : Euc a →ᵃ[ℝ] Euc b) (x v : Euc a) : L (x + v) = L x + L.linear v := by
  have h := L.map_vadd x v
  simp only [vadd_eq_add] at h
  rw [add_comm x, h, add_comm]

theorem affine_sub (L : Euc a →ᵃ[ℝ] Euc b) (x y : Euc a) : L x - L y = L.linear (x - y) := by
  have h := affine_add L y (x - y)
  rw [add_sub_cancel] at h
  rw [h, add_sub_cancel_left]

/-- A linear map vanishing on the differences of an open set vanishes. -/
theorem linear_eq_zero_of_open {W : Set (Euc a)} (hW : IsOpen W) {x : Euc a} (hx : x ∈ W)
    (g : Euc a →ₗ[ℝ] Euc b) (h : ∀ w ∈ W, g (w - x) = 0) : g = 0 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW x hx
  set t : ℝ := r / (2 * (‖v‖ + 1)) with ht
  have htpos : 0 < t := div_pos hr (by positivity)
  have hmem : x + t • v ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    have h1 : t * (‖v‖ + 1) = r / 2 := by
      rw [ht]
      field_simp
      ring
    have h2 : t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
    linarith
  have h3 := h _ hmem
  rw [add_sub_cancel_left, map_smul] at h3
  exact (smul_eq_zero.1 h3).resolve_left htpos.ne'

theorem linear_injective_of_injOn {W : Set (Euc a)} (hW : IsOpen W) (hne : W.Nonempty)
    {L : Euc a →ᵃ[ℝ] Euc b} (hinj : InjOn L W) : Function.Injective L.linear := by
  obtain ⟨x, hx⟩ := hne
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW x hx
  set t : ℝ := r / (2 * (‖v‖ + 1)) with ht
  have htpos : 0 < t := div_pos hr (by positivity)
  have hmem : x + t • v ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    have h1 : t * (‖v‖ + 1) = r / 2 := by
      rw [ht]
      field_simp
      ring
    have h2 : t * ‖v‖ ≤ t * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) htpos.le
    linarith
  have h3 : L (x + t • v) = L x := by
    rw [affine_add, map_smul, hv, smul_zero, add_zero]
  have h4 := hinj hmem hx h3
  have h5 : t • v = 0 := by
    have := congrArg (fun z => z - x) h4
    simpa using this
  exact (smul_eq_zero.1 h5).resolve_left htpos.ne'

theorem dim_le_of_pl_injOn {W : Set (Euc a)} (hW : IsOpen W) (hne : W.Nonempty)
    {f : Euc a → Euc b} (hf : IsPLMap (Subtype.val : W → Euc a) (fun x => f x.1))
    (hinj : InjOn f W) : a ≤ b := by
  obtain ⟨W', hW', hne', hsub, L, hL⟩ := exists_affine_piece hf hW hne Subset.rfl
  have h := linear_injective_of_injOn hW' hne' (L := L) (fun x hx y hy h => by
    refine hinj (hsub hx) (hsub hy) ?_
    rw [hL hx, hL hy, h])
  simpa using LinearMap.finrank_le_finrank_of_injective h

end PLTools

/-! ### Charts of a PL manifold -/

section Manifold

variable {N n : ℕ} {A : Set (Euc N)}

theorem dim_le_of_nhd (c b : BallChart A) {x : Euc N} (hc : c.dom ∈ 𝓝[A] x)
    (hb : b.dom ∈ 𝓝[A] x) (hxA : x ∈ A) : c.k ≤ b.k := by
  have hx : x ∈ c.dom := mem_of_mem_nhdsWithin hxA hc
  obtain ⟨Ω, hΩ, hxΩ, hsub⟩ := mem_nhdsWithin.1 (inter_mem hc hb)
  obtain ⟨W, hW, hne, hWc, hWΩ⟩ := exists_open_cinv c hx hΩ hxΩ
  have hdom : ∀ y ∈ W, cinv c y ∈ b.dom := fun y hy => by
    have hy' := openCube_subset_cube _ (hWc hy)
    exact (hsub ⟨hWΩ y hy, c.dom_subset (cinv_mem_dom c hy')⟩).2
  refine dim_le_of_pl_injOn hW hne (f := fun y => b.map (cinv c y))
    (pl_comp (pl_mono (hWc.trans (openCube_subset_cube _)) (pl_cinv c)) (pl_cmap b) hdom) ?_
  intro y hy y' hy' h
  exact cinv_injOn c (openCube_subset_cube _ (hWc hy)) (openCube_subset_cube _ (hWc hy'))
    (cmap_injOn b (hdom y hy) (hdom y' hy') h)

/-- A ball chart around a point of a PL manifold. -/
def manifoldChart (h : IsPLManifold n A) (x : Euc N) (hx : x ∈ A) : BallChart A where
  k := n
  dom := Classical.choose (h.2 x hx)
  dom_subset := (Classical.choose_spec (h.2 x hx)).1
  dom_ball := (Classical.choose_spec (h.2 x hx)).2.2
  exists_nhd := ⟨x, hx, (Classical.choose_spec (h.2 x hx)).2.1⟩
  toCube := Classical.choice (Classical.choose_spec (h.2 x hx)).2.2.2

theorem manifoldChart_nhd (h : IsPLManifold n A) (x : Euc N) (hx : x ∈ A) :
    (manifoldChart h x hx).dom ∈ 𝓝[A] x := (Classical.choose_spec (h.2 x hx)).2.1

/-- Every ball chart of a PL `n`-manifold has dimension `n`. -/
theorem chart_dim (h : IsPLManifold n A) (c : BallChart A) : c.k = n := by
  obtain ⟨x, hx, hc⟩ := c.exists_nhd
  have h1 := dim_le_of_nhd c (manifoldChart h x hx) hc (manifoldChart_nhd h x hx) hx
  have h2 := dim_le_of_nhd (manifoldChart h x hx) c (manifoldChart_nhd h x hx) hc hx
  exact le_antisymm h1 h2

end Manifold

end ImplicitAtlas.Full.EQ.MFWellPosed.Product

end
