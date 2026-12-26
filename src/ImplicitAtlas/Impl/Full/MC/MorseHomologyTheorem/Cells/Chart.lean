import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Local
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Flow

/-!
# Adapted coordinates at a critical point

Coordinates `(G, H)` with `G = 0` the ascending set and `H = 0` the descending set, the sign of the
Hessian on the two leaf tangents and the invariance of the leaf tangents under the flow.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

attribute [local instance 2000] ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}
  {F : GradientFlow J f}

theorem tangentSt (hMS : IsMorseSmale F) : TangentStatement F :=
  ((ImplicitAtlas.Impl.Full.MC.StableManifold.proved E X M f hMS.1).2 J F)

/-- The leaf tangent as a subspace of the model space. -/
def leafT (F : GradientFlow J f) (l : Filter ℝ) (x : X) : Submodule ℝ E := leafTangent F l x

theorem finrank_leaf {W : Set X} {l : Filter ℝ} {k : ℕ} (h : LeafChartStatement F W l k) {x : X}
    (hx : x ∈ W) : Module.finrank ℝ (leafT F l x) = k := by
  show Module.finrank ℝ (leafTangent F l x) = k
  obtain ⟨ι, -, -, hr, hd⟩ := h
  rw [← hr] at hx
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨h1, h2, -⟩ := hd a
  rw [← h2, LinearMap.finrank_range_of_inj h1]
  exact Module.finrank_fin_fun ℝ

theorem index_le (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) :
    morseIndex E f p ≤ Module.finrank ℝ E := by
  haveI := M.symp.finite
  obtain ⟨W, hW, -⟩ := (tangentSt hMS p hp).1
  rw [← hW]
  exact Submodule.finrank_le W

theorem finrank_stableT (hMS : IsMorseSmale F) {p x : X} (hp : p ∈ criticalLocus E f)
    (hx : x ∈ stable F p) :
    Module.finrank ℝ (leafT F atTop x) = morseIndex E f p :=
  finrank_leaf (tangentSt hMS p hp).2.1 hx

theorem finrank_unstableT (hMS : IsMorseSmale F) {p x : X} (hp : p ∈ criticalLocus E f)
    (hx : x ∈ unstable F p) :
    Module.finrank ℝ (leafT F atBot x) = Module.finrank ℝ E - morseIndex E f p :=
  finrank_leaf (tangentSt hMS p hp).2.2.1 hx

/-- The derivative of a map to a Euclidean space, on the model space. -/
def dmap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : X → V) (y : X) : E →L[ℝ] V :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) G y

theorem ker_leaf (hMS : IsMorseSmale F) {W : Set X} {l : Filter ℝ} {d m : ℕ}
    (h : LeafChartStatement F W l d) (hdm : d + m = Module.finrank ℝ E) (G : X → (Fin m → ℝ))
    (N : Set X) (hN : IsOpen N)
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) ∞ G N) (hz : ∀ y ∈ N, y ∈ W → G y = 0)
    {y : X} (hyN : y ∈ N) (hyW : y ∈ W) (hs : Function.Surjective (dmap (E := E) G y)) :
    LinearMap.ker (dmap (E := E) G y).toLinearMap = leafT F l y := by
  haveI := M.symp.finite
  have hfr := finrank_leaf h hyW
  obtain ⟨ι, hι, -, hr, hd⟩ := h
  rw [← hr] at hyW
  obtain ⟨a, rfl⟩ := hyW
  obtain ⟨h1, h2, -⟩ := hd a
  have hev : (G ∘ ι) =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [(hN.preimage hι.continuous).mem_nhds hyN] with b hb
    exact hz _ hb (hr ▸ mem_range_self b)
  have h0 : mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin m → ℝ) (G ∘ ι) a = 0 := by
    rw [hev.mfderiv_eq]
    exact mfderiv_const
  have hGd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin m → ℝ) G (ι a) :=
    (hG.contMDiffAt (hN.mem_nhds hyN)).mdifferentiableAt (by exact_mod_cast le_top)
  have hιd : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ι a :=
    hι.mdifferentiableAt (by exact_mod_cast le_top)
  rw [mfderiv_comp a hGd hιd] at h0
  have hle : leafT F l (ι a) ≤ LinearMap.ker (dmap (E := E) G (ι a)).toLinearMap := by
    show leafTangent F l (ι a) ≤ _
    rw [← h2]
    rintro _ ⟨b, rfl⟩
    exact congrArg (fun T : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) => T b) h0
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hrk := (dmap (E := E) G (ι a)).toLinearMap.finrank_range_add_finrank_ker
  have htop : LinearMap.range (dmap (E := E) G (ι a)).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hs
  rw [htop, finrank_top, Module.finrank_fin_fun] at hrk
  rw [hfr]
  omega

/-! ## The flow and the leaf tangents -/

theorem act_smooth (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F.act t) :=
  F.smooth.comp (contMDiff_const.prod_mk contMDiff_id)

theorem act_mdiff (t : ℝ) (x : X) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x :=
  (act_smooth t).mdifferentiableAt (by exact_mod_cast le_top)

/-- The linearized flow. -/
def dact (F : GradientFlow J f) (t : ℝ) (x : X) : E →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act t) x

theorem dact_comp (s t : ℝ) (x : X) (v : E) :
    dact F s (F.act t x) (dact F t x v) = dact F (s + t) x v := by
  have e : F.act s ∘ F.act t = F.act (s + t) := funext fun y => (F.compose s t y).symm
  have h := mfderiv_comp x (act_mdiff (F := F) s (F.act t x)) (act_mdiff (F := F) t x)
  rw [e] at h
  exact (congrArg (fun T : E →L[ℝ] E => T v) h).symm

theorem dact_zero (x : X) (v : E) : dact F 0 x v = v := by
  have e : F.act 0 = id := funext F.initial
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act 0) x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    rw [e]
    exact mfderiv_id
  exact congrArg (fun T : E →L[ℝ] E => T v) h

theorem metric_congr {y z : X} (h : y = z) (a b : E) : metric J y a b = metric J z a b := by
  subst h; rfl

theorem leaf_flow (l : Filter ℝ) (τ : ℝ) (hl : Tendsto (fun t : ℝ => t + τ) l l) (x : X)
    (v : E) (hv : v ∈ leafT F l x) : dact F τ x v ∈ leafT F l (F.act τ x) := by
  have key : leafT F l x ≤
      Submodule.comap (dact F τ x).toLinearMap (leafT F l (F.act τ x)) := by
    refine Submodule.span_le.mpr fun w hw => ?_
    refine Submodule.subset_span ?_
    have hw' : Tendsto (fun t => metric J (F.act t x) (dact F t x w) (dact F t x w)) l (𝓝 0) := hw
    show Tendsto (fun t => metric J (F.act t (F.act τ x)) (dact F t (F.act τ x) (dact F τ x w))
      (dact F t (F.act τ x) (dact F τ x w))) l (𝓝 0)
    refine (hw'.comp hl).congr fun t => ?_
    show metric J (F.act (t + τ) x) (dact F (t + τ) x w) (dact F (t + τ) x w) = _
    rw [dact_comp, metric_congr (F.compose t τ x)]
  exact key hv

theorem gradient_solves (x : X) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t x) 0 (1 : ℝ) = (MC.gradient J f x : E) := by
  have h := (F.solves x 0).2
  refine h.trans ?_
  exact congrArg (fun z => (MC.gradient J f z : E)) (F.initial x)

theorem dact_gradient (τ : ℝ) (x : X) :
    dact F τ x (MC.gradient J f x) = (MC.gradient J f (F.act τ x) : E) := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t x) 0 := (F.solves x 0).1
  have h0 : F.act 0 x = x := F.initial x
  have hτ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act τ) (F.act 0 x) := act_mdiff τ _
  have h := mfderiv_comp (0:ℝ) hτ hu
  have e : (F.act τ ∘ fun t => F.act t x) = fun t => F.act t (F.act τ x) := by
    funext t
    show F.act τ (F.act t x) = F.act t (F.act τ x)
    rw [← F.compose, add_comm, F.compose]
  rw [e] at h
  have h1 := congrArg (fun T : ℝ →L[ℝ] E => T 1) h
  refine Eq.trans ?_ (h1.symm.trans (gradient_solves (F.act τ x)))
  show _ = dact F τ (F.act 0 x) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t x) 0 (1:ℝ))
  rw [gradient_solves]
  have : ∀ y z : X, y = z → ∀ a : E, dact F τ y a = dact F τ z a := by
    intro y z h a; subst h; rfl
  rw [this _ _ h0]

/-- A function vanishing along the orbit has derivative zero on the gradient. -/
theorem dmap_gradient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (G : X → V) (y : X)
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G y)
    (h : (fun t => G (F.act t y)) =ᶠ[𝓝 0] fun _ => 0) :
    dmap (E := E) G y (MC.gradient J f y) = 0 := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t y) 0 := (F.solves y 0).1
  have h0 : F.act 0 y = y := F.initial y
  have hG' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) G (F.act 0 y) := by rwa [h0]
  have hc := mfderiv_comp (0:ℝ) hG' hu
  have hz : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (G ∘ fun t => F.act t y) 0 = 0 := by
    have h' : (G ∘ fun t => F.act t y) =ᶠ[𝓝 0] fun _ => (0:V) := h
    rw [h'.mfderiv_eq]
    exact mfderiv_const
  rw [hz] at hc
  have h1 := congrArg (fun T : ℝ →L[ℝ] V => T 1) hc
  have h2 : (0 : V) = dmap (E := E) G (F.act 0 y)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => F.act t y) 0 (1:ℝ)) := h1
  rw [gradient_solves] at h2
  have : ∀ a b : X, a = b → ∀ w : E, dmap (E := E) G a w = dmap (E := E) G b w := by
    intro a b h w; subst h; rfl
  rw [this _ _ h0] at h2
  exact h2.symm

/-! ## The sign of the Hessian on the leaf tangents -/

theorem hess_symm [IsManifold 𝓘(ℝ, E) ∞ X] (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (p : X)
    (v w : E) : hessian E f p v w = hessian E f p w v := by
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : extChartAt 𝓘(ℝ, E) p p ∈ (extChartAt 𝓘(ℝ, E) p).target := mem_extChartAt_target p
  have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
      (extChartAt 𝓘(ℝ, E) p).target :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm))
      (extChartAt 𝓘(ℝ, E) p p) :=
    ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
      (by exact_mod_cast le_refl _)).differentiableAt hd1
  have h1 : ∀ᶠ y in 𝓝 (extChartAt 𝓘(ℝ, E) p p),
      HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
      (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y) y := by
    filter_upwards [hopen.mem_nhds hy0] with y hy
    exact ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
  exact second_derivative_symmetric_of_eventually h1 hg2.hasFDerivAt v w

theorem hess_sign (hMS : IsMorseSmale F) {p : X} (hp : p ∈ criticalLocus E f) :
    (∀ v : E, v ∈ leafT F atTop p → v ≠ 0 → hessian E f p v v < 0) ∧
    (∀ v : E, v ∈ leafT F atBot p → v ≠ 0 → 0 < hessian E f p v v) := by
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hMS.1.1
  have hinj := hMS.1.2 p hp
  obtain ⟨g, hg⟩ : ∃ g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, g v w = metric J p v w := by
    refine ⟨LinearMap.mk₂ ℝ (fun v w => metric J p v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (b + c)) = _
      rw [map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (r • b)) = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  obtain ⟨A, hgA⟩ : ∃ A : E →L[ℝ] E, ∀ v w, g (A v) w = hessian E f p v w := by
    refine ⟨fderiv ℝ (ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.chartField (MC.gradient J f) p)
      (extChartAt 𝓘(ℝ, E) p p), fun v w => ?_⟩
    rw [hg]
    exact ImplicitAtlas.Impl.Full.MC.StableManifold.metric_fderiv_gradient M J f hf p hp v w
  have hHsym := hess_symm (E := E) hf p
  have hgsym : ∀ v w, g v w = g w v := fun v w => by
    rw [hg, hg]
    exact metric_symm J p v w
  have hgpos : ∀ v, v ≠ 0 → 0 < g v v := fun v hv => by
    rw [hg]
    exact metric_pos J p v hv
  obtain ⟨k, m, a, b, L, ha, hb, hAL, hgL⟩ :=
    ImplicitAtlas.Impl.Full.MC.StableManifold.exists_eigenframe g hgsym hgpos A.toLinearMap
    (fun v w => by
      change g (A v) w = g v (A w)
      rw [hgA, hgsym v, hgA, hHsym])
    (fun v v' h => by
      have h1 : hessian E f p v = hessian E f p v' := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [← hgA, ← hgA]
        exact congrArg (fun z => g z w) h
      exact hinj h1)
  have hH : ∀ z z' : ImplicitAtlas.Impl.Full.MC.StableManifold.Ph k m,
      hessian E f p (L z) (L z') =
      -(∑ i, a i * z.1 i * z'.1 i) + ∑ j, b j * z.2 j * z'.2 j := by
    intro z z'
    rw [← hgA]
    change g (A.toLinearMap (L z)) (L z') = _
    rw [hAL, hgL, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have heig : ∀ (c : ℝ) (v : E), (∀ w : E, hessian E f p v w = c * metric J p v w) →
      ∀ z, L z = v → (∀ i, c ≠ -a i → z.1 i = 0) ∧ (∀ j, c ≠ b j → z.2 j = 0) := by
    intro c v hv z hz
    have hAv : A v = c • v := by
      by_contra hne
      have h0 : g (A v - c • v) (A v - c • v) = 0 := by
        have h1 : ∀ w, g (A v - c • v) w = 0 := by
          intro w
          rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hgA, hg, hv,
            smul_eq_mul, sub_self]
        exact h1 _
      exact (hgpos _ (sub_ne_zero.mpr hne)).ne' h0
    have h2 : L (fun i => -(a i) * z.1 i, fun j => b j * z.2 j) = L (c • z) := by
      rw [← hAL, map_smul, hz]
      exact hAv
    have h3 := L.injective h2
    constructor
    · intro i hi
      have h4 : -(a i) * z.1 i = c * z.1 i := congrFun (congrArg Prod.fst h3) i
      have h5 : (c - -a i) * z.1 i = 0 := by linear_combination -h4
      exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hi)
    · intro j hj
      have h4 : b j * z.2 j = c * z.2 j := congrFun (congrArg Prod.snd h3) j
      have h5 : (c - b j) * z.2 j = 0 := by linear_combination -h4
      exact (mul_eq_zero.mp h5).resolve_left (sub_ne_zero.mpr hj)
  have htan := tangentSt hMS p hp
  constructor
  · intro v hv hv0
    let S : Submodule ℝ E := LinearMap.range (L.toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
    have hsub : (show Submodule ℝ E from hessianDirections J f p (Set.Iio 0)) ≤ S := by
      refine Submodule.span_le.mpr fun u hu => ?_
      obtain ⟨c, hc, hu⟩ := hu
      obtain ⟨z, hz⟩ := L.surjective (show E from u)
      have h2 : z.2 = 0 := funext fun j =>
        (heig c u hu z hz).2 j (ne_of_lt (lt_trans hc (hb j)))
      refine ⟨z.1, ?_⟩
      show L (z.1, 0) = u
      rw [← h2]
      exact hz
    have hvS : v ∈ S := by
      refine hsub ?_
      have e : leafT F atTop p = hessianDirections J f p (Set.Iio 0) := htan.2.2.2.1
      rw [← e]
      exact hv
    obtain ⟨z1, hz1⟩ := hvS
    have hz1' : L (z1, 0) = v := hz1
    have hz10 : z1 ≠ 0 := by
      intro h
      apply hv0
      rw [← hz1', h]
      exact map_zero L
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz10
    rw [← hz1', hH]
    have h1 : 0 < ∑ i, a i * z1 i * z1 i := by
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · rw [mul_assoc]; exact mul_nonneg (ha j).le (mul_self_nonneg _)
      · rw [mul_assoc]; exact mul_pos (ha i) (mul_self_pos.mpr hi)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    linarith
  · intro v hv hv0
    let S : Submodule ℝ E := LinearMap.range (L.toLinearMap ∘ₗ LinearMap.inr ℝ _ _)
    have hsub : (show Submodule ℝ E from hessianDirections J f p (Set.Ioi 0)) ≤ S := by
      refine Submodule.span_le.mpr fun u hu => ?_
      obtain ⟨c, hc, hu⟩ := hu
      obtain ⟨z, hz⟩ := L.surjective (show E from u)
      have h1 : z.1 = 0 := funext fun i =>
        (heig c u hu z hz).1 i (ne_of_gt (lt_trans (neg_neg_of_pos (ha i)) hc))
      refine ⟨z.2, ?_⟩
      show L (0, z.2) = u
      rw [← h1]
      exact hz
    have hvS : v ∈ S := by
      refine hsub ?_
      have e : leafT F atBot p = hessianDirections J f p (Set.Ioi 0) := htan.2.2.2.2
      rw [← e]
      exact hv
    obtain ⟨z2, hz2⟩ := hvS
    have hz2' : L (0, z2) = v := hz2
    have hz20 : z2 ≠ 0 := by
      intro h
      apply hv0
      rw [← hz2', h]
      exact map_zero L
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hz20
    rw [← hz2', hH]
    have h1 : 0 < ∑ j, b j * z2 j * z2 j := by
      refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
      · rw [mul_assoc]; exact mul_nonneg (hb i).le (mul_self_nonneg _)
      · rw [mul_assoc]; exact mul_pos (hb j) (mul_self_pos.mpr hj)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero, zero_add]
    exact h1

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
