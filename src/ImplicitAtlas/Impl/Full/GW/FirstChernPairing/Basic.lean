import ImplicitAtlas.Specs.Full.GW.TameGeometry

/-! The pairing with the first Chern class. Complex frames along a singular simplex are built by
transporting a frame radially through nearby fibres; the winding of the determinant of an edge
frame with respect to a filling frame then gives an integral cocycle. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Chern
open ImplicitAtlas.Full.AN.SingHom
open Bundle Set Filter

/-! ### Vector fields along maps -/

section Fields

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Continuity at a point of a tangent vector field along a map. -/
def VAt {P : Type} [TopologicalSpace P] (g : P → X) (v : P → E) (p₀ : P) : Prop :=
  ContinuousAt (fun p => (⟨g p, v p⟩ : TangentBundle 𝓘(ℝ, E) X)) p₀

def Dom (E : Type) {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (c : X) : Set X :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).baseSet

def chartTo (c q : X) : E →L[ℝ] E :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).continuousLinearMapAt ℝ q

def chartFrom (c q : X) : E →L[ℝ] E :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).symmL ℝ q

theorem mem_dom (c : X) : c ∈ Dom E c :=
  FiberBundle.mem_baseSet_trivializationAt' c

theorem dom_open (c : X) : IsOpen (Dom E c) :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).open_baseSet

theorem chartFrom_chartTo {c q : X} (h : q ∈ Dom E c) (v : E) :
    chartFrom c q (chartTo c q v) = v :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).symmL_continuousLinearMapAt h v

theorem chartTo_chartFrom {c q : X} (h : q ∈ Dom E c) (v : E) :
    chartTo c q (chartFrom c q v) = v :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).continuousLinearMapAt_symmL h v

variable {P : Type} [TopologicalSpace P] {g : P → X} {v w : P → E} {p₀ : P}

theorem vat_iff (c : X) (h : g p₀ ∈ Dom E c) :
    VAt g v p₀ ↔ ContinuousAt g p₀ ∧ ContinuousAt (fun p => chartTo c (g p) (v p)) p₀ := by
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c with he
  have hz : (⟨g p₀, v p₀⟩ : TangentBundle 𝓘(ℝ, E) X) ∈ e.source := e.mem_source.2 h
  have happ : ∀ p, g p ∈ e.baseSet → chartTo c (g p) (v p) = (e ⟨g p, v p⟩).2 := by
    intro p hp
    change e.linearMapAt ℝ (g p) (v p) = _
    rw [e.coe_linearMapAt_of_mem hp]
  unfold VAt ContinuousAt
  rw [e.tendsto_nhds_iff hz]
  refine and_congr_right fun hg => ?_
  have hg' : Tendsto g (𝓝 p₀) (𝓝 (g p₀)) := hg
  have heq : (fun p => (e ⟨g p, v p⟩).2) =ᶠ[𝓝 p₀] fun p => chartTo c (g p) (v p) := by
    filter_upwards [hg'.eventually (e.open_baseSet.mem_nhds h)] with p hp
    exact (happ p hp).symm
  rw [← happ p₀ h]
  exact tendsto_congr' heq

theorem VAt.continuousAt (h : VAt g v p₀) : ContinuousAt g p₀ :=
  ((vat_iff (g p₀) (mem_dom (g p₀))).1 h).1

theorem VAt.chart (h : VAt g v p₀) {c : X} (hc : g p₀ ∈ Dom E c) :
    ContinuousAt (fun p => chartTo c (g p) (v p)) p₀ :=
  ((vat_iff c hc).1 h).2

theorem vat_of_chart (hg : ContinuousAt g p₀) (c : X) (hc : g p₀ ∈ Dom E c)
    (h : ContinuousAt (fun p => chartTo c (g p) (v p)) p₀) : VAt g v p₀ :=
  (vat_iff c hc).2 ⟨hg, h⟩

theorem VAt.add (h : VAt g v p₀) (h' : VAt g w p₀) : VAt g (fun p => v p + w p) p₀ := by
  refine vat_of_chart h.continuousAt (g p₀) (mem_dom _) ?_
  simp only [map_add]
  exact (h.chart (mem_dom _)).add (h'.chart (mem_dom _))

theorem VAt.smul {f : P → ℝ} (hf : ContinuousAt f p₀) (h : VAt g v p₀) :
    VAt g (fun p => f p • v p) p₀ := by
  refine vat_of_chart h.continuousAt (g p₀) (mem_dom _) ?_
  simp only [map_smul]
  exact hf.smul (h.chart (mem_dom _))

theorem VAt.sub (h : VAt g v p₀) (h' : VAt g w p₀) : VAt g (fun p => v p - w p) p₀ := by
  have := h.add (VAt.smul (f := fun _ => (-1 : ℝ)) continuousAt_const h')
  simpa [sub_eq_add_neg] using this

theorem vat_zero (hg : ContinuousAt g p₀) : VAt g (fun _ => (0 : E)) p₀ := by
  refine vat_of_chart hg (g p₀) (mem_dom _) ?_
  simp only [map_zero]
  exact continuousAt_const

theorem vat_sum {ι : Type} (s : Finset ι) (u : ι → P → E) (hg : ContinuousAt g p₀)
    (h : ∀ i ∈ s, VAt g (u i) p₀) : VAt g (fun p => ∑ i ∈ s, u i p) p₀ := by
  refine vat_of_chart hg (g p₀) (mem_dom _) ?_
  simp only [map_sum]
  exact tendsto_finset_sum s fun i hi => (h i hi).chart (mem_dom _)

theorem VAt.congr (h : VAt g v p₀) (e : ∀ᶠ p in 𝓝 p₀, v p = w p) : VAt g w p₀ := by
  refine ContinuousAt.congr h ?_
  filter_upwards [e] with p hp
  rw [hp]

theorem VAt.comp {Q : Type} [TopologicalSpace Q] {φ : Q → P} {q₀ : Q} (h : VAt g v (φ q₀))
    (hφ : ContinuousAt φ q₀) : VAt (fun q => g (φ q)) (fun q => v (φ q)) q₀ :=
  ContinuousAt.comp (g := fun p => (⟨g p, v p⟩ : TangentBundle 𝓘(ℝ, E) X)) h hφ

theorem vat_from (hg : ContinuousAt g p₀) (c : X) (hc : g p₀ ∈ Dom E c) {y : P → E}
    (hy : ContinuousAt y p₀) : VAt g (fun p => chartFrom c (g p) (y p)) p₀ := by
  refine vat_of_chart hg c hc (hy.congr ?_)
  filter_upwards [hg.eventually ((dom_open c).mem_nhds hc)] with p hp
  exact (chartTo_chartFrom hp _).symm

theorem vat_apply {ι : Type} [Fintype ι] (G : P → (ι → ℂ) →ₗ[ℝ] E) (u : P → ι → ℂ)
    (hg : ContinuousAt g p₀) (hG : ∀ a, VAt g (fun p => G p a) p₀) (hu : ContinuousAt u p₀) :
    VAt g (fun p => G p (u p)) p₀ := by
  let β := Module.finBasis ℝ (ι → ℂ)
  have e : (fun p => G p (u p)) = fun p => ∑ i, β.repr (u p) i • G p (β i) := by
    funext p
    conv_lhs => rw [← β.sum_repr (u p)]
    simp only [map_sum, map_smul]
  rw [e]
  refine vat_sum Finset.univ _ hg fun i _ => ?_
  refine VAt.smul ?_ (hG (β i))
  have hc : Continuous (β.coord i) := (β.coord i).continuous_of_finiteDimensional
  exact hc.continuousAt.comp hu

theorem clm_continuousAt {Z V F : Type} [TopologicalSpace Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z → V →L[ℝ] F} {z₀ : Z} (h : ∀ y, ContinuousAt (fun z => f z y) z₀) :
    ContinuousAt f z₀ := by
  let β := Module.finBasis ℝ V
  let C : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (β.coord i)
  have e : f = fun z => ∑ i, (C i).smulRight (f z (β i)) := by
    funext z
    refine ContinuousLinearMap.ext fun y => ?_
    conv_lhs => rw [← β.sum_repr y]
    simp [C, map_sum]
  rw [e]
  refine tendsto_finset_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ V F (C i)).continuous.continuousAt).comp (h (β i))

end Fields

/-! ### Simplices -/

def vtx (k : ℕ) (i : Fin (k + 1)) : Delta k := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

def pt {k : ℕ} (N i : ℕ) (p : Delta k) : Delta k :=
  ⟨(vtx k 0).1 + min ((i : ℝ) / N) 1 • (p.1 - (vtx k 0).1),
    (convex_stdSimplex ℝ _).add_smul_sub_mem (vtx k 0).2 p.2
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩

theorem continuous_pt {k N i : ℕ} : Continuous (pt (k := k) N i) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

theorem pt_zero {k N : ℕ} (p : Delta k) : pt N 0 p = vtx k 0 := by
  refine Subtype.ext ?_
  simp [pt]

theorem pt_last {k N : ℕ} (hN : 0 < N) (p : Delta k) : pt N N p = p := by
  refine Subtype.ext ?_
  have : (N : ℝ) ≠ 0 := by positivity
  simp [pt, div_self this]

theorem dist_pt {k N i : ℕ} (p : Delta k) : dist (pt N i p) (pt N (i + 1) p) ≤ 1 / N := by
  have hd : ‖p.1 - (vtx k 0).1‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    have h1 := p.2.1 j
    have h2 := (mem_Icc_of_mem_stdSimplex p.2 j).2
    have h3 := (vtx k 0).2.1 j
    have h4 := (mem_Icc_of_mem_stdSimplex (vtx k 0).2 j).2
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have ha : |min ((i : ℝ) / N) 1 - min (((i + 1 : ℕ) : ℝ) / N) 1| ≤ 1 / N := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    rw [show (i : ℝ) / N - ((i + 1 : ℕ) : ℝ) / N = -(1 / N) by push_cast; ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [Subtype.dist_eq, dist_eq_norm]
  have e : (pt N i p).1 - (pt N (i + 1) p).1 =
      (min ((i : ℝ) / N) 1 - min (((i + 1 : ℕ) : ℝ) / N) 1) • (p.1 - (vtx k 0).1) := by
    simp only [pt]
    module
  rw [e, norm_smul, Real.norm_eq_abs]
  calc _ ≤ (1 / (N : ℝ)) * 1 := mul_le_mul ha hd (norm_nonneg _) (by positivity)
    _ = 1 / N := mul_one _

/-- A continuous logarithm on a simplex. -/
theorem exists_log {k : ℕ} (h : Delta k → ℂ) (hc : Continuous h) (h0 : ∀ p, h p ≠ 0) :
    ∃ L : C(Delta k, ℂ), ∀ p, Complex.exp (L p) = h p := by
  have key : ∃ δ > 0, ∀ p p' : Delta k, dist p p' < δ → ‖h p' / h p - 1‖ < 1 := by
    have hq : Continuous fun z : Delta k × Delta k => h z.2 / h z.1 :=
      (hc.comp continuous_snd).div (hc.comp continuous_fst) fun z => h0 _
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hq) 1 one_pos
    refine ⟨δ, hδ, fun p p' hp => ?_⟩
    have := H (a := (p, p)) (b := (p, p')) (by
      rw [Prod.dist_eq]
      exact max_lt (by simpa using hδ) hp)
    rw [dist_comm, dist_eq_norm] at this
    simpa only [div_self (h0 p)] using this
  obtain ⟨δ, hδ, H⟩ := key
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN' : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) < δ := by
    push_cast
    exact hN
  let r : ℕ → Delta k → ℂ := fun i p => h (pt (N + 1) (i + 1) p) / h (pt (N + 1) i p)
  have hr : ∀ i p, r i p ∈ Complex.slitPlane := by
    intro i p
    have h1 : ‖r i p - 1‖ < 1 := H _ _ (lt_of_le_of_lt (dist_pt p) hN')
    have h2 : |(r i p - 1).re| ≤ ‖r i p - 1‖ := by
      rw [Complex.norm_eq_abs]
      exact Complex.abs_re_le_abs _
    have h3 := (abs_le.1 h2).1
    rw [Complex.sub_re, Complex.one_re] at h3
    rw [Complex.mem_slitPlane_iff]
    left
    linarith
  have hr0 : ∀ i p, r i p ≠ 0 := fun i p => Complex.slitPlane_ne_zero (hr i p)
  have hrc : ∀ i, Continuous (r i) := fun i =>
    (hc.comp continuous_pt).div (hc.comp continuous_pt) fun p => h0 _
  let L : C(Delta k, ℂ) :=
    ⟨fun p => Complex.log (h (vtx k 0)) + ∑ i ∈ Finset.range (N + 1), Complex.log (r i p),
      continuous_const.add (continuous_finset_sum _ fun i _ => (hrc i).clog (hr i))⟩
  refine ⟨L, fun p => ?_⟩
  have tel : ∀ m, h (vtx k 0) * ∏ i ∈ Finset.range m, r i p = h (pt (N + 1) m p) := by
    intro m
    induction m with
    | zero => rw [Finset.prod_range_zero, mul_one, pt_zero]
    | succ m ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih]
      exact mul_div_cancel₀ _ (h0 _)
  change Complex.exp (Complex.log (h (vtx k 0)) +
    ∑ i ∈ Finset.range (N + 1), Complex.log (r i p)) = h p
  rw [Complex.exp_add, Complex.exp_sum, Complex.exp_log (h0 _),
    Finset.prod_congr rfl fun i _ => Complex.exp_log (hr0 i p), tel, pt_last (Nat.succ_pos N)]

/-- Change of a logarithm along an edge. -/
def wd (L : C(Delta 1, ℂ)) : ℂ := L (endpoint 1) - L (endpoint 0)

theorem wd_eq (L L' : C(Delta 1, ℂ)) (h : ∀ t, Complex.exp (L t) = Complex.exp (L' t)) :
    wd L = wd L' := by
  set Z : C(Delta 1, ℂ) := L - L' with hZdef
  have hZ : ∀ t, Complex.exp (Z t) = 1 := by
    intro t
    rw [hZdef, ContinuousMap.sub_apply, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have hn : ∀ t, ∃ n : ℤ, Z t = n * (2 * Real.pi * Complex.I) := fun t =>
    Complex.exp_eq_one_iff.1 (hZ t)
  choose n hn using hn
  have him : ∀ t, (Z t).im / (2 * Real.pi) = n t := by
    intro t
    rw [hn t]
    have : (2 * Real.pi) ≠ 0 := by positivity
    simp [this]
  haveI : PreconnectedSpace (Delta 1) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hc : Continuous fun t => (Z t).im / (2 * Real.pi) :=
    (Complex.continuous_im.comp Z.continuous).div_const _
  have half : ∀ a b, n a < n b → False := by
    intro a b hlt
    have h1 : (n a : ℝ) + 1 ≤ n b := by exact_mod_cast hlt
    have hmem : ((n a : ℝ) + 1 / 2) ∈ Icc ((Z a).im / (2 * Real.pi)) ((Z b).im / (2 * Real.pi)) := by
      rw [mem_Icc, him, him]
      constructor <;> linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hc hmem
    simp only [him] at ht
    have h2 : (2 : ℤ) * n t = 2 * n a + 1 := by
      have : (2 : ℝ) * n t = 2 * n a + 1 := by linarith
      exact_mod_cast this
    omega
  have key : n (endpoint 1) = n (endpoint 0) := by
    rcases lt_trichotomy (n (endpoint 1)) (n (endpoint 0)) with hlt | heq | hlt
    · exact (half _ _ hlt).elim
    · exact heq
    · exact (half _ _ hlt).elim
  have e : Z (endpoint 1) = Z (endpoint 0) := by rw [hn, hn (endpoint 0), key]
  rw [hZdef, ContinuousMap.sub_apply, ContinuousMap.sub_apply] at e
  unfold wd
  linear_combination e

theorem face_a : faceMap 1 0 (endpoint 0) = faceMap 1 2 (endpoint 1) := by
  refine Subtype.ext (funext fun k => ?_)
  fin_cases k <;> rfl

theorem face_b : faceMap 1 0 (endpoint 1) = faceMap 1 1 (endpoint 1) := by
  refine Subtype.ext (funext fun k => ?_)
  fin_cases k <;> rfl

theorem face_c : faceMap 1 1 (endpoint 0) = faceMap 1 2 (endpoint 0) := by
  refine Subtype.ext (funext fun k => ?_)
  fin_cases k <;> rfl

theorem face_face (i j : Fin 3) (i' j' : Fin 3) (a b : Fin 4)
    (h : ∀ x : Delta 1, faceMap 2 a (faceMap 1 i x) = faceMap 2 b (faceMap 1 j x)) :
    (faceMap 2 a).comp (faceMap 1 i) = (faceMap 2 b).comp (faceMap 1 j) :=
  ContinuousMap.ext h

theorem face10 : (faceMap 2 1).comp (faceMap 1 0) = (faceMap 2 0).comp (faceMap 1 0) :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun k => by fin_cases k <;> rfl)

theorem face20 : (faceMap 2 2).comp (faceMap 1 0) = (faceMap 2 0).comp (faceMap 1 1) :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun k => by fin_cases k <;> rfl)

theorem face30 : (faceMap 2 3).comp (faceMap 1 0) = (faceMap 2 0).comp (faceMap 1 2) :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun k => by fin_cases k <;> rfl)

theorem face21 : (faceMap 2 2).comp (faceMap 1 1) = (faceMap 2 1).comp (faceMap 1 1) :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun k => by fin_cases k <;> rfl)

theorem face31 : (faceMap 2 3).comp (faceMap 1 1) = (faceMap 2 1).comp (faceMap 1 2) :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun k => by fin_cases k <;> rfl)

theorem face32 : (faceMap 2 3).comp (faceMap 1 2) = (faceMap 2 2).comp (faceMap 1 2) :=
  ContinuousMap.ext fun x => Subtype.ext (funext fun k => by fin_cases k <;> rfl)

/-! ### A path of invertible matrices -/

theorem exists_matrix_path {n : ℕ} (A0 A1 : Matrix (Fin n) (Fin n) ℂ) (h0 : A0.det ≠ 0)
    (h1 : A1.det ≠ 0) : ∃ C : unitInterval → Matrix (Fin n) (Fin n) ℂ,
      Continuous C ∧ C 0 = A0 ∧ C 1 = A1 ∧ ∀ s, (C s).det ≠ 0 := by
  let p : Polynomial ℂ :=
    (A0.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • (A1 - A0).map Polynomial.C).det
  have hev : ∀ z : ℂ, p.eval z = (A0 + z • (A1 - A0)).det := by
    intro z
    change (Polynomial.evalRingHom z) p = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have e0 : p.eval 0 = A0.det := by rw [hev]; simp
  have e1 : p.eval 1 = A1.det := by rw [hev]; simp
  have hp : p ≠ 0 := by
    intro h
    apply h0
    rw [← e0, h, Polynomial.eval_zero]
  have hfin : {z : ℂ | p.IsRoot z}.Countable := (Polynomial.finite_setOf_isRoot hp).countable
  have hpc := Set.Countable.isPathConnected_compl_of_one_lt_rank (E := ℂ)
    (by rw [Complex.rank_real_complex]; exact_mod_cast (by norm_num : (1 : ℕ) < 2)) hfin
  have m0 : (0 : ℂ) ∈ {z : ℂ | p.IsRoot z}ᶜ := fun h => h0 (e0 ▸ h)
  have m1 : (1 : ℂ) ∈ {z : ℂ | p.IsRoot z}ᶜ := fun h => h1 (e1 ▸ h)
  have j := hpc.joinedIn 0 m0 1 m1
  let γ := j.somePath
  refine ⟨fun s => A0 + γ s • (A1 - A0),
    continuous_const.add (γ.continuous.smul continuous_const), by simp, by simp, fun s => ?_⟩
  have := j.somePath_mem s
  intro hz
  exact this (show p.eval (γ s) = 0 by rw [hev]; exact hz)

/-! ### Frames -/

section Frame

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

/-- The complex structure in the model fibre. -/
def jm (x : X) : E →L[ℝ] E := J.ac.endo x

theorem jm_sq (x : X) (v : E) : jm J x (jm J x v) = -v := J.ac.sq x v

variable {n : ℕ} {x : X}

theorem frameEval_add (f : J.Frame n x) (a b : Fin n → ℂ) :
    J.frameEval f (a + b) = J.frameEval f a + J.frameEval f b := by
  letI := J.fiberModule x
  exact map_add (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from f) a b

theorem frameEval_smul (f : J.Frame n x) (r : ℝ) (a : Fin n → ℂ) :
    J.frameEval f (r • a) = r • (show E from J.frameEval f a) := by
  letI := J.fiberModule x
  let F : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := f
  have e : r • a = (r : ℂ) • a := by
    funext i
    simp [Complex.real_smul]
  change F (r • a) = _
  rw [e, F.map_smul]
  change (r : ℂ).re • (show E from F a) + (r : ℂ).im • jm J x (F a) = _
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero]
  rfl

/-- A frame evaluated in the model fibre. -/
def fev (f : J.Frame n x) (a : Fin n → ℂ) : E := J.frameEval f a

def frameInv (f : J.Frame n x) (u : E) : Fin n → ℂ :=
  letI := J.fiberModule x
  (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from f).symm u

theorem frameInv_eval (f : J.Frame n x) (a : Fin n → ℂ) : frameInv J f (J.frameEval f a) = a := by
  letI := J.fiberModule x
  exact (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from f).symm_apply_apply a

theorem eval_frameInv (f : J.Frame n x) (u : E) : J.frameEval f (frameInv J f u) = u := by
  letI := J.fiberModule x
  exact (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from f).apply_symm_apply u

/-- A frame read as a real linear equivalence with the model fibre. -/
def toReal (f : J.Frame n x) : (Fin n → ℂ) ≃ₗ[ℝ] E where
  toFun := J.frameEval f
  invFun := frameInv J f
  map_add' := frameEval_add J f
  map_smul' := frameEval_smul J f
  left_inv := frameInv_eval J f
  right_inv := eval_frameInv J f

/-- A real linear equivalence intertwining multiplication by `i` with `J` is a frame. -/
def mkFrame (x : X) (G : (Fin n → ℂ) ≃ₗ[ℝ] E)
    (hG : ∀ a, G (Complex.I • a) = jm J x (G a)) : J.Frame n x :=
  letI := J.fiberModule x
  show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from
  { toFun := G
    invFun := G.symm
    left_inv := G.left_inv
    right_inv := G.right_inv
    map_add' := G.map_add
    map_smul' := fun z a => by
      have e : z • a = z.re • a + z.im • (Complex.I • a) := by
        funext i
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
        rw [← mul_assoc, ← add_mul, Complex.re_add_im]
      change G (z • a) = z.re • G a + z.im • jm J x (G a)
      rw [e, map_add, map_smul, map_smul, hG] }

theorem detRatio_mul (f g h : J.Frame n x) :
    J.detRatio f g * J.detRatio g h = J.detRatio f h := by
  letI := J.fiberModule x
  let F : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := f
  let G : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := g
  let H : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := h
  change LinearMap.det (F.trans G.symm).toLinearMap * LinearMap.det (G.trans H.symm).toLinearMap =
    LinearMap.det (F.trans H.symm).toLinearMap
  rw [mul_comm, ← LinearMap.det_comp]
  congr 1
  refine LinearMap.ext fun a => ?_
  change H.symm (G (G.symm (F a))) = H.symm (F a)
  rw [G.apply_symm_apply]

theorem detRatio_ne_zero (f g : J.Frame n x) : J.detRatio f g ≠ 0 := by
  letI := J.fiberModule x
  let F : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := f
  let G : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := g
  exact (LinearEquiv.isUnit_det' (F.trans G.symm)).ne_zero

theorem detRatio_eq_det (f g : J.Frame n x) : J.detRatio f g =
    Matrix.det (Matrix.of fun i j => frameInv J g (J.frameEval f (Pi.single j 1)) i) := by
  letI := J.fiberModule x
  let F : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := f
  let G : (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := g
  change LinearMap.det (F.trans G.symm).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  congr 1

theorem exists_rframe [FiniteDimensional ℝ E] (x : X) :
    ∃ G : (Fin (Module.finrank ℝ E / 2) → ℂ) ≃ₗ[ℝ] E,
      ∀ a, G (Complex.I • a) = jm J x (G a) := by
  letI := J.fiberModule x
  haveI : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) := ⟨fun r z v => by
    change (r • z).re • (show E from v) + (r • z).im • jm J x v =
      r • (z.re • (show E from v) + z.im • jm J x v)
    simp [Complex.smul_re, Complex.smul_im, smul_add, mul_smul]⟩
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := (inferInstance : FiniteDimensional ℝ E)
  haveI : Module.Finite ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have h1 : Module.finrank ℝ ℂ * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) =
      Module.finrank ℝ E := Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)
  rw [Complex.finrank_real_complex] at h1
  have h2 : Module.finrank ℂ (Fin (Module.finrank ℝ E / 2) → ℂ) =
      Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
    rw [Module.finrank_fin_fun]
    omega
  let f := LinearEquiv.ofFinrankEq _ _ h2
  refine ⟨f.restrictScalars ℝ, fun a => ?_⟩
  change f (Complex.I • a) = _
  rw [f.map_smul]
  change Complex.I.re • (show E from f a) + Complex.I.im • jm J x (f a) = jm J x (f a)
  simp

variable [IsManifold 𝓘(ℝ, E) ∞ X]

theorem VAt.J_apply {P : Type} [TopologicalSpace P] {g : P → X} {v : P → E} {p₀ : P}
    (h : VAt g v p₀) : VAt g (fun p => jm J (g p) (v p)) p₀ := by
  have hs := J.smooth
  unfold SmoothOnTangent at hs
  exact ContinuousAt.comp (g := fun w : TangentBundle 𝓘(ℝ, E) X =>
    (⟨w.1, J.ac.endo w.1 w.2⟩ : TangentBundle 𝓘(ℝ, E) X)) hs.continuous.continuousAt h

theorem continuous_detRatio [FiniteDimensional ℝ E] {P : Type} [TopologicalSpace P] (σ : P → X)
    (f g : ∀ p, J.Frame n (σ p)) (hf : ∀ a p₀, VAt σ (fun p => fev J (f p) a) p₀)
    (hg : ∀ a p₀, VAt σ (fun p => fev J (g p) a) p₀) :
    Continuous fun p => J.detRatio (f p) (g p) := by
  have key : ∀ (u : P → E) p₀, VAt σ u p₀ → ContinuousAt (fun p => frameInv J (g p) (u p)) p₀ := by
    intro u p₀ hu
    set c := σ p₀ with hc
    have hσ : ContinuousAt σ p₀ := hu.continuousAt
    let Mp : P → (Fin n → ℂ) →L[ℝ] E := fun p =>
      LinearMap.toContinuousLinearMap
        ((chartTo c (σ p)).toLinearMap ∘ₗ (toReal J (g p)).toLinearMap)
    have hMc : ContinuousAt Mp p₀ := clm_continuousAt fun a => (hg a p₀).chart (mem_dom _)
    let B : E →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
      ((toReal J (g p₀)).symm.toLinearMap ∘ₗ (chartFrom c c).toLinearMap)
    let N : P → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := fun p => B ∘L Mp p
    have hN : ContinuousAt N p₀ :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℂ) E (Fin n → ℂ) B).continuous.continuousAt.comp hMc
    have hN0 : N p₀ = 1 := by
      refine ContinuousLinearMap.ext fun a => ?_
      change frameInv J (g p₀) (chartFrom c c (chartTo c c (J.frameEval (g p₀) a))) = a
      rw [chartFrom_chartTo (mem_dom c)]
      exact frameInv_eval J (g p₀) a
    have hunit : ∀ᶠ p in 𝓝 p₀, IsUnit (N p) := by
      refine hN.eventually (Units.isOpen.mem_nhds ?_)
      rw [hN0]
      exact isUnit_one
    have hdom : ∀ᶠ p in 𝓝 p₀, σ p ∈ Dom E c := hσ.eventually ((dom_open c).mem_nhds (mem_dom c))
    have hinv : ContinuousAt (fun p => Ring.inverse (N p)) p₀ := by
      have h1 : ContinuousAt Ring.inverse (N p₀) := by
        rw [hN0]
        exact NormedRing.inverse_continuousAt (1 : ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ))ˣ)
      exact h1.comp hN
    have hB : ContinuousAt (fun p => B (chartTo c (σ p) (u p))) p₀ :=
      B.continuous.continuousAt.comp (hu.chart (mem_dom _))
    have hmain : ContinuousAt (fun p => Ring.inverse (N p) (B (chartTo c (σ p) (u p)))) p₀ :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hinv.prod hB)
    refine hmain.congr ?_
    filter_upwards [hunit, hdom] with p hp hd
    have e : N p (frameInv J (g p) (u p)) = B (chartTo c (σ p) (u p)) := by
      change B (chartTo c (σ p) (J.frameEval (g p) (frameInv J (g p) (u p)))) = _
      rw [eval_frameInv]
    rw [← e]
    have h := congrArg (fun T : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => T (frameInv J (g p) (u p)))
      (Ring.inverse_mul_cancel (N p) hp)
    exact h
  simp only [detRatio_eq_det]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  exact (continuous_apply i).continuousAt.comp (key _ p₀ (hf _ p₀))

/-! ### Transport through nearby fibres -/

structure Cover (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] where
  s : Finset X
  ρ : PartitionOfUnity s X univ
  sub : ρ.IsSubordinate fun c => Dom E c.1

theorem exists_cover [CompactSpace X] [T2Space X] : Nonempty (Cover E X) := by
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => Dom E x)
    (fun x _ => (dom_open x).mem_nhds (mem_dom x))
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := s) isClosed_univ
    (fun c : s => Dom E c.1) (fun c => dom_open c.1) (fun x hx => by
      obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨c, hc⟩, h⟩)
  exact ⟨⟨s, ρ, hρ⟩⟩

variable (a : Cover E X)

def Φ (q r : X) : E →L[ℝ] E := ∑ c : a.s, a.ρ c q • (chartFrom c.1 r ∘L chartTo c.1 q)

def Ψ (q r : X) : E →L[ℝ] E :=
  (2⁻¹ : ℝ) • (Φ a q r - (jm J r ∘L Φ a q r ∘L jm J q))

def Good (q r : X) : Prop := ∀ c : a.s, q ∈ tsupport (a.ρ c) → r ∈ Dom E c.1

theorem Φ_apply (q r : X) (v : E) :
    Φ a q r v = ∑ c : a.s, a.ρ c q • chartFrom c.1 r (chartTo c.1 q v) := by
  simp [Φ]

theorem Ψ_apply (q r : X) (v : E) :
    Ψ J a q r v = (2⁻¹ : ℝ) • (Φ a q r v - jm J r (Φ a q r (jm J q v))) := rfl

theorem Φ_self (q : X) (v : E) : Φ a q q v = v := by
  have h1 : ∀ c : a.s, a.ρ c q • chartFrom c.1 q (chartTo c.1 q v) = a.ρ c q • v := by
    intro c
    by_cases h : a.ρ c q = 0
    · simp [h]
    · rw [chartFrom_chartTo (a.sub c (subset_tsupport _ h))]
  have h2 : ∑ c, a.ρ c q = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact a.ρ.sum_eq_one (mem_univ q)
  rw [Φ_apply, Finset.sum_congr rfl fun c _ => h1 c, ← Finset.sum_smul, h2, one_smul]

theorem Ψ_self (q : X) (v : E) : Ψ J a q q v = v := by
  rw [Ψ_apply, Φ_self, Φ_self, jm_sq, sub_neg_eq_add, ← two_smul ℝ v, smul_smul]
  norm_num

theorem Ψ_comm (q r : X) (v : E) : jm J r (Ψ J a q r v) = Ψ J a q r (jm J q v) := by
  simp only [Ψ_apply, map_smul, map_sub, jm_sq, map_neg, sub_neg_eq_add]
  rw [add_comm]

theorem vat_Φ {P : Type} [TopologicalSpace P] {g h : P → X} {v : P → E} {p₀ : P}
    (hh : ContinuousAt h p₀) (hv : VAt g v p₀) (hG : Good a (g p₀) (h p₀)) :
    VAt h (fun p => Φ a (g p) (h p) (v p)) p₀ := by
  have hg := hv.continuousAt
  simp only [Φ_apply]
  refine vat_sum Finset.univ _ hh fun c _ => ?_
  by_cases hc : g p₀ ∈ tsupport (a.ρ c)
  · have h1 : g p₀ ∈ Dom E c.1 := a.sub c hc
    refine VAt.smul ((a.ρ c).continuous.continuousAt.comp hg) ?_
    exact vat_from hh c.1 (hG c hc) (hv.chart h1)
  · refine (vat_zero hh).congr ?_
    have : ∀ᶠ p in 𝓝 p₀, g p ∈ (tsupport (a.ρ c))ᶜ :=
      hg.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hc)
    filter_upwards [this] with p hp
    rw [image_eq_zero_of_nmem_tsupport hp, zero_smul]

theorem vat_Ψ {P : Type} [TopologicalSpace P] {g h : P → X} {v : P → E} {p₀ : P}
    (hh : ContinuousAt h p₀) (hv : VAt g v p₀) (hG : Good a (g p₀) (h p₀)) :
    VAt h (fun p => Ψ J a (g p) (h p) (v p)) p₀ := by
  simp only [Ψ_apply]
  have h1 := vat_Φ a hh hv hG
  have h2 := VAt.J_apply J (vat_Φ a hh (VAt.J_apply J hv) hG)
  exact VAt.smul continuousAt_const (h1.sub h2)

theorem exists_step [FiniteDimensional ℝ E] {P : Type} [PseudoMetricSpace P] [CompactSpace P]
    (σ : C(P, X)) : ∃ δ > 0, ∀ p p' : P, dist p p' < δ →
      Good a (σ p) (σ p') ∧ Function.Bijective (Ψ J a (σ p) (σ p')) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set G : Set (P × P) := {z | Good a (σ z.1) (σ z.2) ∧
    Function.Bijective (Ψ J a (σ z.1) (σ z.2))} with hGdef
  have hG : ∀ p₀ : P, G ∈ 𝓝 (p₀, p₀) := by
    intro p₀
    have hq : Good a (σ p₀) (σ p₀) := fun c hc => a.sub c hc
    have h1c : ContinuousAt (fun z : P × P => σ z.1) (p₀, p₀) :=
      (σ.continuous.comp continuous_fst).continuousAt
    have h2c : ContinuousAt (fun z : P × P => σ z.2) (p₀, p₀) :=
      (σ.continuous.comp continuous_snd).continuousAt
    have hgood : ∀ᶠ z in 𝓝 (p₀, p₀), Good a (σ z.1) (σ z.2) := by
      refine eventually_all.2 fun c => ?_
      by_cases hc : σ p₀ ∈ tsupport (a.ρ c)
      · have h1 : σ p₀ ∈ Dom E c.1 := a.sub c hc
        filter_upwards [h2c.eventually ((dom_open c.1).mem_nhds h1)] with z hz _ using hz
      · filter_upwards [h1c.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hc)]
          with z hz h using absurd h hz
    let c₀ := σ p₀
    let Mz : P × P → E →L[ℝ] E := fun z =>
      chartTo c₀ (σ z.2) ∘L Ψ J a (σ z.1) (σ z.2) ∘L chartFrom c₀ (σ z.1)
    have hM : ContinuousAt Mz (p₀, p₀) := by
      refine clm_continuousAt fun y => ?_
      have h1 : VAt (fun z : P × P => σ z.1) (fun z => chartFrom c₀ (σ z.1) y) (p₀, p₀) :=
        vat_from h1c c₀ (mem_dom _) continuousAt_const
      have h2 := vat_Ψ J a (h := fun z : P × P => σ z.2) h2c h1 hq
      exact h2.chart (mem_dom _)
    have hM0 : Mz (p₀, p₀) = 1 := by
      refine ContinuousLinearMap.ext fun y => ?_
      change chartTo c₀ c₀ (Ψ J a c₀ c₀ (chartFrom c₀ c₀ y)) = y
      rw [Ψ_self]
      exact chartTo_chartFrom (mem_dom _) y
    have hunit : ∀ᶠ z in 𝓝 (p₀, p₀), IsUnit (Mz z) := by
      refine hM.eventually (Units.isOpen.mem_nhds ?_)
      rw [hM0]
      exact isUnit_one
    have hbij : ∀ᶠ z in 𝓝 (p₀, p₀), Function.Bijective (Ψ J a (σ z.1) (σ z.2)) := by
      filter_upwards [hunit, h1c.eventually ((dom_open (E := E) c₀).mem_nhds (mem_dom c₀)),
        h2c.eventually ((dom_open (E := E) c₀).mem_nhds (mem_dom c₀))] with z hu h1 h2
      have e : ⇑(Ψ J a (σ z.1) (σ z.2)) =
          chartFrom c₀ (σ z.2) ∘ Mz z ∘ chartTo c₀ (σ z.1) := by
        funext v
        change _ = chartFrom c₀ (σ z.2) (chartTo c₀ (σ z.2) (Ψ J a (σ z.1) (σ z.2)
          (chartFrom c₀ (σ z.1) (chartTo c₀ (σ z.1) v))))
        rw [chartFrom_chartTo h1, chartFrom_chartTo h2]
      rw [e]
      have b1 : Function.Bijective (chartTo c₀ (σ z.1)) :=
        Function.bijective_iff_has_inverse.2
          ⟨chartFrom c₀ (σ z.1), chartFrom_chartTo h1, chartTo_chartFrom h1⟩
      have b2 : Function.Bijective (chartFrom c₀ (σ z.2)) :=
        Function.bijective_iff_has_inverse.2
          ⟨chartTo c₀ (σ z.2), chartTo_chartFrom h2, chartFrom_chartTo h2⟩
      exact b2.comp ((ContinuousLinearMap.isUnit_iff_bijective.1 hu).comp b1)
    exact hgood.and hbij
  have hK : IsCompact (range fun p : P => (p, p)) :=
    isCompact_range (continuous_id.prod_mk continuous_id)
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open (isOpen_interior (s := G))
    (by
      rintro _ ⟨p, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (hG p))
  refine ⟨δ, hδ, fun p p' hp => ?_⟩
  have : (p, p') ∈ G := by
    refine interior_subset (h ?_)
    rw [Metric.mem_thickening_iff]
    refine ⟨(p, p), ⟨p, rfl⟩, ?_⟩
    rw [Prod.dist_eq]
    exact max_lt (by simpa using hδ) (by rwa [dist_comm])
  exact this

/-- The frame obtained after `i` transport steps. -/
def chain {α V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (b : α → V ≃ₗ[ℝ] W) (s : ℕ → α → W ≃ₗ[ℝ] W) : ℕ → α → V ≃ₗ[ℝ] W
  | 0 => b
  | i + 1 => fun p => (chain b s i p).trans (s i p)

theorem exists_frame_along [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] {k : ℕ}
    (b : X → (Fin n → ℂ) ≃ₗ[ℝ] E) (hb : ∀ x a, b x (Complex.I • a) = jm J x (b x a))
    (σ : C(Delta k, X)) : ∃ G : Delta k → (Fin n → ℂ) ≃ₗ[ℝ] E,
      (∀ p a, G p (Complex.I • a) = jm J (σ p) (G p a)) ∧
      ∀ a p₀, VAt σ (fun p => G p a) p₀ := by
  obtain ⟨a⟩ := exists_cover (E := E) (X := X)
  obtain ⟨δ, hδ, hstep⟩ := exists_step J a σ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set K := N + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos N
  have hN' : (1 : ℝ) / K < δ := by
    rw [hK]
    push_cast
    exact hN
  have hs : ∀ (i : ℕ) (p : Delta k), Good a (σ (pt K i p)) (σ (pt K (i + 1) p)) ∧
      Function.Bijective (Ψ J a (σ (pt K i p)) (σ (pt K (i + 1) p))) := fun i p =>
    hstep _ _ (lt_of_le_of_lt (dist_pt p) hN')
  let step : ℕ → Delta k → E ≃ₗ[ℝ] E := fun i p =>
    LinearEquiv.ofBijective (Ψ J a (σ (pt K i p)) (σ (pt K (i + 1) p))).toLinearMap (hs i p).2
  let G := chain (fun p : Delta k => b (σ (pt K 0 p))) step
  have compat : ∀ i p w, G i p (Complex.I • w) = jm J (σ (pt K i p)) (G i p w) := by
    intro i
    induction i with
    | zero => exact fun p w => hb _ w
    | succ i ih =>
      intro p w
      change Ψ J a (σ (pt K i p)) (σ (pt K (i + 1) p)) (G i p (Complex.I • w)) =
        jm J (σ (pt K (i + 1) p)) (Ψ J a (σ (pt K i p)) (σ (pt K (i + 1) p)) (G i p w))
      rw [ih, Ψ_comm]
  have cont : ∀ i w p₀, VAt (fun p => σ (pt K i p)) (fun p => G i p w) p₀ := by
    intro i
    induction i with
    | zero =>
      intro w p₀
      have e : (fun p : Delta k => (⟨σ (pt K 0 p), G 0 p w⟩ : TangentBundle 𝓘(ℝ, E) X)) =
          fun _ => ⟨σ (vtx k 0), b (σ (vtx k 0)) w⟩ := by
        funext p
        change (⟨σ (pt K 0 p), b (σ (pt K 0 p)) w⟩ : TangentBundle 𝓘(ℝ, E) X) = _
        rw [pt_zero]
      unfold VAt
      rw [e]
      exact continuousAt_const
    | succ i ih =>
      intro w p₀
      exact vat_Ψ J a (g := fun p => σ (pt K i p)) (h := fun p => σ (pt K (i + 1) p))
        (σ.continuous.comp continuous_pt).continuousAt (ih w p₀) (hs i p₀).1
  refine ⟨G K, fun p w => ?_, fun w p₀ => ?_⟩
  · rw [compat K p w, pt_last hKpos]
  · have e : (fun p => σ (pt K K p)) = σ := funext fun p => by rw [pt_last hKpos]
    have := cont K w p₀
    rwa [e] at this

/-- The complex linear transition between two frames given over the reals. -/
def transition (x : X) (g h : (Fin n → ℂ) ≃ₗ[ℝ] E) (hg : ∀ a, g (Complex.I • a) = jm J x (g a))
    (hh : ∀ a, h (Complex.I • a) = jm J x (h a)) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  letI := J.fiberModule x
  (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from mkFrame J x h hh).trans
    (show (Fin n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x from mkFrame J x g hg).symm

theorem transition_spec (x : X) (g h : (Fin n → ℂ) ≃ₗ[ℝ] E)
    (hg : ∀ a, g (Complex.I • a) = jm J x (g a)) (hh : ∀ a, h (Complex.I • a) = jm J x (h a))
    (a : Fin n → ℂ) : g (transition J x g h hg hh a) = h a :=
  g.apply_symm_apply (h a)

theorem exists_edge [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X]
    (b : X → (Fin n → ℂ) ≃ₗ[ℝ] E) (hb : ∀ x a, b x (Complex.I • a) = jm J x (b x a))
    (e : Simplex 1 X) : ∃ G : Delta 1 → (Fin n → ℂ) ≃ₗ[ℝ] E,
      (∀ t a, G t (Complex.I • a) = jm J (e t) (G t a)) ∧
      (∀ a t₀, VAt e (fun t => G t a) t₀) ∧ ∀ i, G (endpoint i) = b (e (endpoint i)) := by
  obtain ⟨g, hg1, hg2⟩ := exists_frame_along J b hb e
  let T : ∀ t : Delta 1, (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := fun t =>
    transition J (e t) (g t) (b (e t)) (hg1 t) (hb (e t))
  let A : Delta 1 → Matrix (Fin n) (Fin n) ℂ := fun t => LinearMap.toMatrix' (T t).toLinearMap
  have hA : ∀ t, (A t).det ≠ 0 := by
    intro t
    change (LinearMap.toMatrix' (T t).toLinearMap).det ≠ 0
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' (T t)).ne_zero
  obtain ⟨C, hC, hC0, hC1, hCd⟩ := exists_matrix_path (A (endpoint 0)) (A (endpoint 1))
    (hA _) (hA _)
  let s : Delta 1 → unitInterval := fun t => ⟨t.1 1, t.2.1 1, (mem_Icc_of_mem_stdSimplex t.2 1).2⟩
  have hs : Continuous s :=
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _
  have s0 : s (endpoint 0) = 0 := by
    refine Subtype.ext ?_
    change (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0
    simp
  have s1 : s (endpoint 1) = 1 := by
    refine Subtype.ext ?_
    change (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1
    simp
  have hdet : ∀ t, LinearMap.det (Matrix.toLin' (C (s t))) ≠ 0 := fun t => by
    rw [LinearMap.det_toLin']
    exact hCd _
  let K : Delta 1 → (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := fun t =>
    LinearMap.equivOfDetNeZero (Matrix.toLin' (C (s t))) (hdet t)
  have hK : ∀ t a, K t a = (C (s t)).mulVec a := fun t a => rfl
  refine ⟨fun t => ((K t).restrictScalars ℝ).trans (g t), fun t a => ?_, fun a t₀ => ?_,
    fun i => ?_⟩
  · change g t (K t (Complex.I • a)) = jm J (e t) (g t (K t a))
    rw [(K t).map_smul, hg1]
  · change VAt e (fun t => g t (K t a)) t₀
    simp only [hK]
    exact vat_apply (fun t => (g t).toLinearMap) (fun t => (C (s t)).mulVec a)
      e.continuous.continuousAt (fun w => hg2 w t₀)
      (((hC.comp hs).matrix_mulVec continuous_const).continuousAt)
  · refine LinearEquiv.ext fun a => ?_
    change g (endpoint i) (K (endpoint i) a) = b (e (endpoint i)) a
    have hCi : C (s (endpoint i)) = A (endpoint i) := by
      fin_cases i
      · exact (congrArg C s0).trans hC0
      · exact (congrArg C s1).trans hC1
    have e1 : K (endpoint i) a = T (endpoint i) a := by
      rw [hK, hCi]
      change (LinearMap.toMatrix' (T (endpoint i)).toLinearMap).mulVec a = _
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl
    rw [e1]
    exact transition_spec J _ _ _ _ _ a

end Frame

/-! ### The obstruction cocycle -/

section Obstruction

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
  [T2Space X] {M : ClosedSymplectic E X} (J : TameJ M)

omit [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] in
theorem edge_vat (F : Frames J) (e : Simplex 1 X) (a : Fin F.n → ℂ) (t : Delta 1) :
    VAt e (fun t => fev J (F.edge e t) a) t :=
  (F.edge_cont e a).continuousAt

omit [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] in
theorem triangle_vat (F : Frames J) (σ : Simplex 2 X) (a : Fin F.n → ℂ) (p : Delta 2) :
    VAt σ (fun p => fev J (F.triangle σ p) a) p :=
  (F.triangle_cont σ a).continuousAt

theorem nonempty_frames : Nonempty (Frames J) := by
  have base := fun x : X => exists_rframe J x
  choose b hb using base
  let point : ∀ x, J.Frame (Module.finrank ℝ E / 2) x := fun x => mkFrame J x (b x) (hb x)
  have edge : ∀ e : Simplex 1 X, ∃ f : ∀ t, J.Frame (Module.finrank ℝ E / 2) (e t),
      ContinuousFrame J e f ∧ ∀ i, f (endpoint i) = point (e (endpoint i)) := by
    intro e
    obtain ⟨G, hG, hc, he⟩ := exists_edge J b hb e
    refine ⟨fun t => mkFrame J (e t) (G t) (hG t), fun a => ?_, fun i => ?_⟩
    · exact continuous_iff_continuousAt.2 fun t => hc a t
    · change mkFrame J (e (endpoint i)) (G (endpoint i)) (hG _) = mkFrame J _ _ _
      congr 1
      exact he i
  choose ed hec hea using edge
  have tri : ∀ σ : Simplex 2 X, ∃ f : ∀ p, J.Frame (Module.finrank ℝ E / 2) (σ p),
      ContinuousFrame J σ f := by
    intro σ
    obtain ⟨G, hG, hc⟩ := exists_frame_along J b hb σ
    exact ⟨fun p => mkFrame J (σ p) (G p) (hG p), fun a =>
      continuous_iff_continuousAt.2 fun p => hc a p⟩
  choose tr htr using tri
  have lg : ∀ (σ : Simplex 2 X) (i : Fin 3), ∃ L : C(Delta 1, ℂ), ∀ t, Complex.exp (L t) =
      J.detRatio (ed (σ.comp (faceMap 1 i)) t) (tr σ (faceMap 1 i t)) := by
    intro σ i
    refine exists_log _ ?_ fun t => detRatio_ne_zero J _ _
    refine continuous_detRatio J (fun t => σ (faceMap 1 i t)) (fun t => ed (σ.comp (faceMap 1 i)) t)
      (fun t => tr σ (faceMap 1 i t)) (fun a t => ?_) (fun a t => ?_)
    · exact (hec (σ.comp (faceMap 1 i)) a).continuousAt
    · exact VAt.comp (g := σ) (v := fun p => fev J (tr σ p) a) (φ := faceMap 1 i)
        (htr σ a).continuousAt (faceMap 1 i).continuous.continuousAt
  choose L hL using lg
  refine ⟨⟨Module.finrank ℝ E / 2, fun h => ?_, point, ed, hec, hea, tr, htr, L, hL⟩⟩
  obtain ⟨x⟩ := h
  have h1 := (b x).finrank_eq
  rw [Module.finrank_pi_fintype] at h1
  simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  omega

theorem obstruction_eq (F : Frames J) (σ : Simplex 2 X) (W : ∀ p, J.Frame F.n (σ p))
    (hW : ∀ a p₀, VAt σ (fun p => fev J (W p) a) p₀) (ν : Fin 3 → C(Delta 1, ℂ))
    (hν : ∀ i t, Complex.exp (ν i t) =
      J.detRatio (F.edge (σ.comp (faceMap 1 i)) t) (W (faceMap 1 i t))) :
    obstruction F σ = (∑ i : Fin 3, (-1 : ℝ) ^ i.val * (wd (ν i)).im) / (2 * Real.pi) := by
  obtain ⟨H, hH⟩ := exists_log (fun q => J.detRatio (W q) (F.triangle σ q))
    (continuous_detRatio J σ W (F.triangle σ) hW (fun a p => triangle_vat J F σ a p))
    (fun q => detRatio_ne_zero J _ _)
  have h : ∀ i : Fin 3, wd (F.logDet σ i) =
      wd (ν i) + (H (faceMap 1 i (endpoint 1)) - H (faceMap 1 i (endpoint 0))) := by
    intro i
    have := wd_eq (F.logDet σ i) (ν i + H.comp (faceMap 1 i)) (fun t => by
      have e1 : Complex.exp ((ν i + H.comp (faceMap 1 i)) t) =
          J.detRatio (F.edge (σ.comp (faceMap 1 i)) t) (W (faceMap 1 i t)) *
            J.detRatio (W (faceMap 1 i t)) (F.triangle σ (faceMap 1 i t)) := by
        rw [← hν, ← hH]
        exact Complex.exp_add _ _
      rw [e1, F.exp_logDet]
      exact (detRatio_mul J _ _ _).symm)
    rw [this]
    simp only [wd, ContinuousMap.add_apply, ContinuousMap.comp_apply]
    ring
  have hc : ∀ i : Fin 3, (F.logDet σ i (endpoint 1)).im - (F.logDet σ i (endpoint 0)).im =
      (wd (F.logDet σ i)).im := fun i => by simp [wd]
  unfold obstruction
  congr 1
  simp only [Fin.sum_univ_three, hc, h]
  simp only [face_a, face_b, face_c, Complex.add_im, Complex.sub_im]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  ring

theorem obstruction_int (F : Frames J) (σ : Simplex 2 X) : ∃ m : ℤ, obstruction F σ = m := by
  let D : Delta 2 → ℂ := fun q => J.detRatio (F.point (σ q)) (F.triangle σ q)
  have hD : ∀ q, D q ≠ 0 := fun q => detRatio_ne_zero J _ _
  have hv : ∀ (i : Fin 3) (j : Fin 2), Complex.exp (F.logDet σ i (endpoint j)) =
      D (faceMap 1 i (endpoint j)) := by
    intro i j
    rw [F.exp_logDet, F.end_agree]
    rfl
  have h1 : Complex.exp (wd (F.logDet σ 0) - wd (F.logDet σ 1) + wd (F.logDet σ 2)) = 1 := by
    simp only [wd, Complex.exp_add, Complex.exp_sub, hv, face_a, face_b, face_c]
    have ha := hD (faceMap 1 2 (endpoint 1))
    have hb := hD (faceMap 1 1 (endpoint 1))
    have hc := hD (faceMap 1 2 (endpoint 0))
    field_simp
    ring
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨m, ?_⟩
  have him := congrArg Complex.im hm
  have e : (wd (F.logDet σ 0) - wd (F.logDet σ 1) + wd (F.logDet σ 2)).im =
      (m : ℝ) * (2 * Real.pi) := by
    rw [him]
    simp
  unfold obstruction
  rw [div_eq_iff (by positivity), ← e]
  simp only [Fin.sum_univ_three, wd, Complex.add_im, Complex.sub_im, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one]
  ring

/-- The obstruction as an additive functional on chains. -/
def total (F : Frames J) : Chain 2 X →ₗ[ℤ] ℝ :=
  Finsupp.lift ℝ ℤ (Simplex 2 X) (obstruction F)

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] in
theorem total_single (F : Frames J) (σ : Simplex 2 X) (m : ℤ) :
    total J F (Finsupp.single σ m) = (m : ℝ) * obstruction F σ := by
  simp [total, Finsupp.lift_apply, zsmul_eq_mul]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] in
theorem total_eq (F : Frames J) (c : Chain 2 X) : total J F c = onChain F c := by
  unfold total onChain
  rw [Finsupp.lift_apply]
  exact Finsupp.sum_congr fun σ _ => by rw [zsmul_eq_mul]

theorem total_boundary (F : Frames J) (b : Chain 3 X) : total J F (boundaryPos 2 b) = 0 := by
  have key : total J F ∘ₗ boundaryPos 2 = 0 := by
    refine Finsupp.lhom_ext fun τ m => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, boundaryPos_single, map_sum]
    simp only [total_single]
    have base : ∀ x : X, ∃ G : (Fin F.n → ℂ) ≃ₗ[ℝ] E, ∀ a, G (Complex.I • a) = jm J x (G a) := by
      intro x
      refine ⟨toReal J (F.point x), fun a => ?_⟩
      letI := J.fiberModule x
      let f : (Fin F.n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := F.point x
      change f (Complex.I • a) = _
      rw [f.map_smul]
      change Complex.I.re • (show E from f a) + Complex.I.im • jm J x (f a) = jm J x (f a)
      simp
    choose b₀ hb₀ using base
    obtain ⟨W, hW, hWc⟩ := exists_frame_along J b₀ hb₀ τ
    have lg : ∀ ι : C(Delta 1, Delta 3), ∃ L : C(Delta 1, ℂ), ∀ t, Complex.exp (L t) =
        J.detRatio (F.edge (τ.comp ι) t) (mkFrame J (τ (ι t)) (W (ι t)) (hW _)) := by
      intro ι
      refine exists_log _ ?_ fun t => detRatio_ne_zero J _ _
      refine continuous_detRatio J (fun t => τ (ι t)) (fun t => F.edge (τ.comp ι) t)
        (fun t => mkFrame J (τ (ι t)) (W (ι t)) (hW _)) (fun a t => ?_) (fun a t => ?_)
      · exact edge_vat J F (τ.comp ι) a t
      · exact VAt.comp (g := τ) (v := fun p => W p a) (φ := ι) (hWc a _) ι.continuous.continuousAt
    choose ν hν using lg
    have hface : ∀ j : Fin 4, obstruction F (τ.comp (faceMap 2 j)) =
        (∑ i : Fin 3, (-1 : ℝ) ^ i.val * (wd (ν ((faceMap 2 j).comp (faceMap 1 i)))).im) /
          (2 * Real.pi) := by
      intro j
      refine obstruction_eq J F (τ.comp (faceMap 2 j))
        (fun p => mkFrame J (τ (faceMap 2 j p)) (W (faceMap 2 j p)) (hW _)) (fun a p => ?_)
        (fun i => ν ((faceMap 2 j).comp (faceMap 1 i))) (fun i t => ?_)
      · exact VAt.comp (g := τ) (v := fun q => W q a) (φ := faceMap 2 j) (hWc a _)
          (faceMap 2 j).continuous.continuousAt
      · exact hν ((faceMap 2 j).comp (faceMap 1 i)) t
    have hsum : ∑ j : Fin 4, (-1 : ℝ) ^ j.val * obstruction F (τ.comp (faceMap 2 j)) = 0 := by
      simp only [hface, Fin.sum_univ_four, Fin.sum_univ_three, face10, face20, face30, face21,
        face31, face32]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
        pow_zero, pow_one]
      ring
    have e : ∀ j : Fin 4, (((-1 : ℤ) ^ (j : ℕ) * m : ℤ) : ℝ) * obstruction F (τ.comp (faceMap 2 j)) =
        (m : ℝ) * ((-1 : ℝ) ^ j.val * obstruction F (τ.comp (faceMap 2 j))) := by
      intro j
      push_cast
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, hsum, mul_zero]
  exact LinearMap.congr_fun key b

theorem onChain_eq (F F' : Frames J) (h : F.n = F'.n) (c : Chain 2 X) (hc : boundary 2 c = 0) :
    onChain F c = onChain F' c := by
  obtain ⟨n, r, P, Ed, Ec, Ea, T, Tc, L, hL⟩ := F
  obtain ⟨n', r', P', Ed', Ec', Ea', T', Tc', L', hL'⟩ := F'
  change n = n' at h
  subst h
  set F : Frames J := ⟨n, r, P, Ed, Ec, Ea, T, Tc, L, hL⟩ with hF
  set F' : Frames J := ⟨n, r', P', Ed', Ec', Ea', T', Tc', L', hL'⟩ with hF'
  have lg : ∀ e : Simplex 1 X, ∃ μ : C(Delta 1, ℂ), ∀ t, Complex.exp (μ t) =
      J.detRatio (Ed' e t) (Ed e t) := by
    intro e
    refine exists_log _ ?_ fun t => detRatio_ne_zero J _ _
    exact continuous_detRatio J e (Ed' e) (Ed e) (fun a t => (Ec' e a).continuousAt)
      (fun a t => (Ec e a).continuousAt)
  choose μ hμ using lg
  let m : Simplex 1 X → ℝ := fun e => (wd (μ e)).im / (2 * Real.pi)
  let Λ : Chain 1 X →ₗ[ℤ] ℝ := Finsupp.lift ℝ ℤ (Simplex 1 X) m
  have hσ : ∀ σ : Simplex 2 X, obstruction F' σ = obstruction F σ +
      ∑ i : Fin 3, (-1 : ℝ) ^ i.val * m (σ.comp (faceMap 1 i)) := by
    intro σ
    have h1 := obstruction_eq J F' σ (T σ) (fun a p => (Tc σ a).continuousAt)
      (fun i => μ (σ.comp (faceMap 1 i)) + L σ i) (fun i t => by
        rw [ContinuousMap.add_apply, Complex.exp_add, hμ, hL]
        exact detRatio_mul J _ _ _)
    have h2 : obstruction F σ =
        (∑ i : Fin 3, (-1 : ℝ) ^ i.val * (wd (L σ i)).im) / (2 * Real.pi) := by
      unfold obstruction
      congr 1
    have h3 : ∀ i : Fin 3, wd (μ (σ.comp (faceMap 1 i)) + L σ i) =
        wd (μ (σ.comp (faceMap 1 i))) + wd (L σ i) := fun i => by
      simp only [wd, ContinuousMap.add_apply]
      ring
    rw [h1, h2]
    simp only [h3, Complex.add_im, m, Fin.sum_univ_three]
    ring
  have hΛ : ∀ (e : Simplex 1 X) (a : ℤ), Λ (Finsupp.single e a) = (a : ℝ) * m e := by
    intro e a
    simp [Λ, Finsupp.lift_apply, zsmul_eq_mul]
  have key : total J F' = total J F + Λ ∘ₗ boundaryPos 1 := by
    refine Finsupp.lhom_ext fun σ k => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, total_single, total_single, boundaryPos_single,
      map_sum, hσ σ, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΛ]
    push_cast
    ring
  have h0 : boundaryPos 1 c = 0 := hc
  rw [← total_eq, ← total_eq, key, LinearMap.add_apply, LinearMap.comp_apply, h0, map_zero,
    add_zero]

omit [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X] [T2Space X] in
theorem relChains_empty (k : ℕ) (c : Chain k X) (h : c ∈ relChains (∅ : Set X) k) : c = 0 := by
  refine Finsupp.ext fun σ => ?_
  rw [Finsupp.zero_apply]
  by_contra hne
  have := (Finsupp.mem_supported ℤ c).1 h (Finsupp.mem_support_iff.2 hne)
  exact this ⟨vtx k 0, rfl⟩

theorem descend (F : Frames J) : ∃ φ : H₂ X →ₗ[ℤ] ℤ, ∀ (c : Chain 2 X)
    (hc : c ∈ relCycles (∅ : Set X) 2), (φ (relClass c hc) : ℝ) = onChain F c := by
  have hk := fun σ : Simplex 2 X => obstruction_int J F σ
  choose k hk using hk
  let Φk : Chain 2 X →ₗ[ℤ] ℤ := Finsupp.lift ℤ ℤ (Simplex 2 X) k
  have hΦ : ∀ c : Chain 2 X, (Φk c : ℝ) = total J F c := by
    intro c
    have : (Int.castAddHom ℝ).toIntLinearMap ∘ₗ Φk = total J F := by
      refine Finsupp.lhom_ext fun σ m => ?_
      rw [LinearMap.comp_apply, total_single, hk σ]
      simp [Φk, Finsupp.lift_apply]
    exact LinearMap.congr_fun this c
  have vanish : (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype ≤
      LinearMap.ker (Φk ∘ₗ (relCycles (∅ : Set X) 2).subtype) := by
    rintro ⟨c, hc⟩ hb
    obtain ⟨b, hb1, a, ha, hab⟩ := Submodule.mem_sup.1 hb
    obtain ⟨d, rfl⟩ := hb1
    have ha0 := relChains_empty 2 a ha
    rw [LinearMap.mem_ker]
    change Φk c = 0
    have hcd : c = boundaryPos 2 d := by
      change boundary 3 d + a = c at hab
      rw [ha0, add_zero] at hab
      exact hab.symm
    have : (Φk c : ℝ) = 0 := by
      rw [hΦ, hcd, total_boundary]
    exact_mod_cast this
  refine ⟨Submodule.liftQ _ (Φk ∘ₗ (relCycles (∅ : Set X) 2).subtype) vanish, fun c hc => ?_⟩
  change (Φk c : ℝ) = _
  rw [hΦ, total_eq]

/-! ### Independence of the tame structure -/

theorem transfer (A B : TameJ M) (F : Frames A) :
    ∃ F' : Frames B, ∀ σ, obstruction F' σ = obstruction F σ := by
  let θ : X → E →ₗ[ℝ] E := fun x =>
    LinearMap.id - (jm B x).toLinearMap ∘ₗ (jm A x).toLinearMap
  have hθ : ∀ x v, θ x v = v - jm B x (jm A x v) := fun x v => rfl
  have hinj : ∀ x, Function.Injective (θ x) := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : jm B x (θ x v) = jm B x v + jm A x v := by
      rw [hθ, map_sub, jm_sq, sub_neg_eq_add]
    rw [hv, map_zero] at h1
    have h2 : jm B x v = -jm A x v := eq_neg_of_add_eq_zero_left h1.symm
    by_contra hne
    have p1 : 0 < M.symp.omega x v (jm A x v) := A.tame x v hne
    have p2 : 0 < M.symp.omega x v (jm B x v) := B.tame x v hne
    have e : M.symp.omega x v (jm B x v) = -M.symp.omega x v (jm A x v) := by
      rw [h2]
      exact map_neg (M.symp.omega x v) _
    linarith
  let Θ : X → E ≃ₗ[ℝ] E := fun x => LinearEquiv.ofBijective (θ x)
    ⟨hinj x, LinearMap.injective_iff_surjective.1 (hinj x)⟩
  have compat : ∀ x v, Θ x (jm A x v) = jm B x (Θ x v) := by
    intro x v
    change θ x (jm A x v) = jm B x (θ x v)
    rw [hθ, hθ, jm_sq, map_neg, map_sub, jm_sq]
    abel
  have hI : ∀ (x : X) (f : A.Frame F.n x) (a : Fin F.n → ℂ),
      ((toReal A f).trans (Θ x)) (Complex.I • a) = jm B x (((toReal A f).trans (Θ x)) a) := by
    intro x f a
    letI := A.fiberModule x
    let f' : (Fin F.n → ℂ) ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := f
    have h1 : toReal A f (Complex.I • a) = jm A x (toReal A f a) := by
      change f' (Complex.I • a) = jm A x (f' a)
      rw [f'.map_smul]
      change Complex.I.re • (show E from f' a) + Complex.I.im • jm A x (f' a) = jm A x (f' a)
      simp
    change Θ x (toReal A f (Complex.I • a)) = jm B x (Θ x (toReal A f a))
    rw [h1, compat]
  let conv : ∀ x : X, A.Frame F.n x → B.Frame F.n x := fun x f =>
    mkFrame B x ((toReal A f).trans (Θ x)) (hI x f)
  have hvat : ∀ {P : Type} [TopologicalSpace P] (g : P → X) (u : P → E) (p₀ : P),
      VAt g u p₀ → VAt g (fun p => Θ (g p) (u p)) p₀ := by
    intro P _ g u p₀ hu
    exact hu.sub (VAt.J_apply B (VAt.J_apply A hu))
  have hdet : ∀ (x : X) (f g : A.Frame F.n x), B.detRatio (conv x f) (conv x g) =
      A.detRatio f g := by
    intro x f g
    rw [detRatio_eq_det, detRatio_eq_det]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    change (toReal A g).symm ((Θ x).symm (Θ x (A.frameEval f (Pi.single j 1)))) i = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨⟨F.n, F.rank, fun x => conv x (F.point x), fun e t => conv (e t) (F.edge e t),
    fun e a => ?_, fun e i => ?_, fun σ p => conv (σ p) (F.triangle σ p), fun σ a => ?_,
    F.logDet, fun σ i t => ?_⟩, fun σ => rfl⟩
  · exact continuous_iff_continuousAt.2 fun t =>
      hvat e _ t (F.edge_cont e a).continuousAt
  · exact congrArg (conv (e (endpoint i))) (F.end_agree e i)
  · exact continuous_iff_continuousAt.2 fun p =>
      hvat σ _ p (F.triangle_cont σ a).continuousAt
  · exact (F.exp_logDet σ i t).trans (hdet _ _ _).symm

end Obstruction

theorem proved : ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X), FirstChernStatement M := by
  intro E X _ _ _ _ M
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI := M.compact
  haveI := M.hausdorff
  have indep : ∀ (A B : TameJ M) (φ ψ : H₂ X →ₗ[ℤ] ℤ), IsFirstChernPairing A φ →
      IsFirstChernPairing B ψ → φ = ψ := by
    intro A B φ ψ hφ hψ
    obtain ⟨F⟩ := hφ.1
    obtain ⟨F', h⟩ := transfer A B F
    refine LinearMap.ext fun x => ?_
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective
      ((relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype) x
    have h1 := hφ.2 F c hc
    have h2 := hψ.2 F' c hc
    have e : onChain F' c = onChain F c := by
      unfold onChain
      exact Finsupp.sum_congr fun σ _ => by rw [h]
    have h3 : (φ (relClass c hc) : ℝ) = (ψ (relClass c hc) : ℝ) := by rw [h1, h2, e]
    exact_mod_cast h3
  refine ⟨fun A => ?_, indep⟩
  obtain ⟨F⟩ := nonempty_frames A
  obtain ⟨φ, hφ⟩ := descend A F
  have hpair : IsFirstChernPairing A φ := by
    refine ⟨⟨F⟩, fun F' c hc => ?_⟩
    rw [hφ c hc]
    rcases isEmpty_or_nonempty X with hX | hX
    · have : c = 0 := Finsupp.ext fun σ => (hX.false (σ (vtx 2 0))).elim
      simp [this, onChain]
    · have h1 := F.rank hX
      have h2 := F'.rank hX
      exact onChain_eq A F F' (by omega) c (relChains_empty 1 _ hc)
  exact ⟨φ, hpair, fun ψ hψ => indep A A ψ φ hψ hpair⟩

end ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
