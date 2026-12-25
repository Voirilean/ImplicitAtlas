import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Flow

/-!
# Spanning vector fields and compositions of flows
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.SmaleTransversality

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

theorem smoothField_zero :
    SmoothField (fun x : X => (0 : TangentSpace 𝓘(ℝ, E) x)) :=
  Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, E) : X → Type _)

theorem smoothField_smul {Z : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} (hZ : SmoothField Z)
    {s : X → ℝ} (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ s) : SmoothField (fun x => s x • Z x) := by
  intro x0
  have h := contMDiffAt_add_smul (IN := 𝓘(ℝ, E))
    (P := fun x => (⟨x, (0 : TangentSpace 𝓘(ℝ, E) x)⟩ : TangentBundle 𝓘(ℝ, E) X)) hZ
    (n0 := x0) (smoothField_zero x0) (hs x0)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact congrArg (fun v => (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) X)) (zero_add (M := E) _).symm

theorem smoothField_add {Y Z : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} (hY : SmoothField Y)
    (hZ : SmoothField Z) : SmoothField (fun x => Y x + Z x) := by
  intro x0
  have h := contMDiffAt_add_smul (IN := 𝓘(ℝ, E))
    (P := fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) X)) hZ
    (n0 := x0) (hY x0) (contMDiffAt_const (c := (1 : ℝ)))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  exact congrArg (fun v : E => (⟨x, (show E from Y x) + v⟩ : TangentBundle 𝓘(ℝ, E) X))
    (one_smul ℝ (α := E) (Z x)).symm

/-- A finite family of smooth vector fields spanning every tangent space. -/
theorem exists_spanning [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] :
    ∃ (m : ℕ) (W : Fin m → ∀ x : X, TangentSpace 𝓘(ℝ, E) x), (∀ i, SmoothField (W i)) ∧
      ∀ x : X, Submodule.span ℝ (Set.range fun i => (show E from W i x)) = ⊤ := by
  have b : ∀ x0 : X, SmoothBumpFunction 𝓘(ℝ, E) x0 := fun x0 => Classical.arbitrary _
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x0 : X => {x | 0 < b x0 x})
    (fun x0 => isOpen_lt continuous_const (b x0).continuous)
    (fun x _ => mem_iUnion.mpr ⟨x, by
      show 0 < b x x
      rw [(b x).eq_one]
      exact one_pos⟩)
  set bs := Module.finBasis ℝ E with hbs
  set e : X → Trivialization E (TotalSpace.proj : TangentBundle 𝓘(ℝ, E) X → X) :=
    fun x0 => trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x0 with he
  set V : T × Fin (Module.finrank ℝ E) → ∀ x : X, TangentSpace 𝓘(ℝ, E) x :=
    fun k x => (e k.1.1).symmL ℝ x (b k.1.1 x • bs k.2) with hV
  have hbase : ∀ x0 x : X, x ∈ (chartAt E x0).source → x ∈ (e x0).baseSet := by
    intro x0 x hx
    rw [he]
    exact hx
  have hsm : ∀ k, SmoothField (V k) := by
    intro k x
    by_cases hx : x ∈ (chartAt E k.1.1).source
    · have h1 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
          (fun y => (e k.1.1).toPartialHomeomorph.symm (y, b k.1.1 y • bs k.2)) x := by
        have h2 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
            (fun y => (y, b k.1.1 y • bs k.2)) x :=
          contMDiffAt_id.prod_mk (((b k.1.1).contMDiff x).smul contMDiffAt_const)
        have h3 := (e k.1.1).contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := ∞)
        have h4 : (x, b k.1.1 x • bs k.2) ∈ (e k.1.1).target :=
          (e k.1.1).mem_target.mpr (hbase _ _ hx)
        exact (h3.contMDiffAt ((e k.1.1).open_target.mem_nhds h4)).comp x h2
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(e k.1.1).open_baseSet.mem_nhds (hbase _ _ hx)] with y hy
      exact (e k.1.1).mk_symm hy _
    · have hz : ∀ᶠ y in 𝓝 x, b k.1.1 y = 0 := by
        have hts : x ∉ tsupport (b k.1.1) := fun h => hx ((b k.1.1).tsupport_subset_chartAt_source h)
        exact not_mem_tsupport_iff_eventuallyEq.mp hts
      refine (smoothField_zero (E := E) x).congr_of_eventuallyEq ?_
      filter_upwards [hz] with y hy
      refine congrArg (fun v => (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
      show (e k.1.1).symmL ℝ y (b k.1.1 y • bs k.2) = 0
      rw [hy, zero_smul, map_zero]
  let q := Fintype.equivFin (T × Fin (Module.finrank ℝ E))
  refine ⟨_, fun i => V (q.symm i), fun i => hsm _, fun x => ?_⟩
  rw [eq_top_iff]
  intro v _
  obtain ⟨x0, hx0, hbx⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  have hbx' : 0 < b x0 x := hbx
  have hxs : x ∈ (chartAt E x0).source := by
    refine (b x0).tsupport_subset_chartAt_source (subset_tsupport _ ?_)
    exact hbx'.ne'
  set w : E := (e x0).continuousLinearMapAt ℝ x v with hw
  have hv : (e x0).symmL ℝ x w = v := (e x0).symmL_continuousLinearMapAt (hbase _ _ hxs) v
  have hsum : v = ∑ j, (bs.repr w j / b x0 x) • V (⟨x0, hx0⟩, j) x := by
    have h1 : (e x0).symmL ℝ x (∑ j, bs.repr w j • bs j) = v := by rw [bs.sum_repr, hv]
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (e x0).symmL ℝ x (bs.repr w j • bs j) =
      (bs.repr w j / b x0 x) • (e x0).symmL ℝ x (b x0 x • bs j)
    rw [_root_.map_smul, _root_.map_smul, smul_smul, div_mul_cancel₀ _ hbx'.ne']
  have key : (show E from v) = ∑ j, (bs.repr w j / b x0 x) • (show E from V (⟨x0, hx0⟩, j) x) :=
    hsum
  rw [show (v : TangentSpace 𝓘(ℝ, E) x) = (show E from v) from rfl, key]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨q (⟨x0, hx0⟩, j), ?_⟩
  show (show E from V (q.symm (q (⟨x0, hx0⟩, j))) x) = _
  rw [q.symm_apply_apply]

/-! ### Compositions of flows -/

section Compose

variable {m : ℕ} {Z : Fin m → ∀ x : X, TangentSpace 𝓘(ℝ, E) x} (θ : ∀ i, SmoothFlow (Z i))

/-- The composition of the flows listed in `l`, run for the times `t i`. -/
def compFlow (l : List (Fin m)) (t : EuclideanSpace ℝ (Fin m)) (x : X) : X :=
  l.foldr (fun i y => (θ i).act (t i) y) x

theorem compFlow_cons (i : Fin m) (l : List (Fin m)) (t : EuclideanSpace ℝ (Fin m)) (x : X) :
    compFlow θ (i :: l) t x = (θ i).act (t i) (compFlow θ l t x) := rfl

theorem compFlow_zero (l : List (Fin m)) (x : X) : compFlow θ l 0 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [compFlow_cons, ih]
    exact (θ i).initial x

theorem contMDiff_coord (i : Fin m) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, ℝ) ∞ (fun t : EuclideanSpace ℝ (Fin m) => t i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff

theorem compFlow_smooth (l : List (Fin m)) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin m)).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun z : EuclideanSpace ℝ (Fin m) × X => compFlow θ l z.1 z.2) := by
  induction l with
  | nil => exact contMDiff_snd
  | cons i l ih =>
    exact (θ i).smooth.comp (((contMDiff_coord i).comp contMDiff_fst).prod_mk ih)

theorem compFlow_inv_left (l : List (Fin m)) (t : EuclideanSpace ℝ (Fin m)) (x : X) :
    compFlow θ l.reverse (-t) (compFlow θ l t x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : ∀ y, compFlow θ (i :: l).reverse (-t) y =
        compFlow θ l.reverse (-t) ((θ i).act (-(t i)) y) := by
      intro y
      unfold compFlow
      rw [List.reverse_cons, List.foldr_append]
      rfl
    rw [h, compFlow_cons, (θ i).neg_act]
    exact ih x

theorem compFlow_inv_right (l : List (Fin m)) (t : EuclideanSpace ℝ (Fin m)) (x : X) :
    compFlow θ l t (compFlow θ l.reverse (-t) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have h : ∀ y, compFlow θ (i :: l).reverse (-t) y =
        compFlow θ l.reverse (-t) ((θ i).act (-(t i)) y) := by
      intro y
      unfold compFlow
      rw [List.reverse_cons, List.foldr_append]
      rfl
    rw [h, compFlow_cons, ih, (θ i).act_neg]

theorem compFlow_level {f : X → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hZ : ∀ i y, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y (Z i y) : ℝ) = (0 : ℝ))
    (l : List (Fin m)) (t : EuclideanSpace ℝ (Fin m)) (x : X) : f (compFlow θ l t x) = f x := by
  have h1 : ∀ (i : Fin m) (s : ℝ) (y : X), f ((θ i).act s y) = f y := by
    intro i s y
    have hd : ∀ r, HasDerivAt (fun r => f ((θ i).act r y)) 0 r := fun r => by
      have h := (θ i).hasDerivAt_comp hf y r
      rwa [hZ] at h
    have h := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
      (fun r => (hd r).deriv) s 0
    rw [h, (θ i).initial]
  induction l with
  | nil => rfl
  | cons i l ih => rw [compFlow_cons, h1, ih]

/-- The derivative at time zero is the corresponding combination of the fields. -/
theorem compFlow_line (l : List (Fin m)) (u : EuclideanSpace ℝ (Fin m)) (x : X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => compFlow θ l (s • u) x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((l.map fun i => u i • (show E from Z i x)).sum)) := by
  induction l with
  | nil =>
    refine (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) x (0 : ℝ)).congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    exact (one_smul ℝ (0 : E)).symm
  | cons i l ih =>
    have hr : HasDerivAt (fun s : ℝ => s * u i) (u i) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u i)
    have h := (θ i).hasMFDerivAt_along hr (u := fun s : ℝ => compFlow θ l (s • u) x) ih
    refine h.congr_mfderiv ?_
    have e0 : compFlow θ l ((0 : ℝ) • u) x = x := by rw [zero_smul]; exact compFlow_zero θ l x
    have hk : ∀ (r : ℝ) (y : X) (w : E), r = 0 → y = x →
        u i • (show E from Z i ((θ i).act r y)) +
          (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((θ i).act r) y w) =
        u i • (show E from Z i x) + w := by
      rintro r y w rfl rfl
      have e1 : (θ i).act 0 = id := funext (θ i).initial
      rw [e1, mfderiv_id]
      rfl
    refine congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) ?_
    rw [List.map_cons, List.sum_cons]
    exact hk _ _ _ (zero_mul _) e0

end Compose

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality
