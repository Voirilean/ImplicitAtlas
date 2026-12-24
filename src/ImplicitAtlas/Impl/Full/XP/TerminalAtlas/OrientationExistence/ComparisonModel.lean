import ImplicitAtlas.Specs.Full.GA.NormalComparison
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# The comparison of Pardon Def 4.1.3 is independent of the model, equivariant and unital

The single geometric input is `chart_natural`: two local product charts `e`, `e'` whose normal
coordinates are related by `ρ` and whose zero slices are related by `ψ` induce, at a point of the
zero slice, the same map of point-local homology as `ψ × ρ`.  The homotopy is
`(w, s) ↦ (pr₁ e' φ e⁻¹ (pr₁ e w, (1 - s) pr₂ e w), ρ pr₂ e w)` on a product neighbourhood.
Independence (`φ = ψ = ρ = id`) and equivariance (`φ`, `ψ`, `ρ` the actions of `g`) are both
instances of the resulting commutative square with the inverse point cross product.  The identity
law follows from the unit of the point cross product.
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.Impl.LocalCross ImplicitAtlas.Full.HA.Impl.PointHomotopy
open ImplicitAtlas.Full.GA.Impl.BoundaryExact

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ComparisonModel

section Abstract
variable (R : Type) [CommRing R]

private theorem cm_pointMap_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (n : ℕ) (f g : C(X,Y)) (h : ∀ v, f v = g v)
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (a : pointH R x n) :
    pointMap R x y n f hf a = pointMap R x y n g hg a := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

private theorem cm_pointMap_id {X : Type} [TopologicalSpace X] (x : X) (n : ℕ) (f : C(X,X))
    (h : ∀ v, f v = v) (hf : Set.MapsTo f {x}ᶜ {x}ᶜ) (a : pointH R x n) :
    pointMap R x x n f hf a = a := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext h
  unfold pointMap
  rw [show pairMap R ({x}ᶜ : Set X) {x}ᶜ (ContinuousMap.id X) hf = 𝟙 _ from pairMap_id R _ hf]
  rw [HomologicalComplex.homologyMap_id]
  rfl

/-- Transport along a chart, evaluated on a class supported in a subset of its source. -/
theorem cm_pointTransport_incl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (exc : PointExcision R) (e : PartialHomeomorph X Y) (x : X)
    (hx : x ∈ e.source) (n : ℕ) (U : Set X) (hU : U ⊆ e.source) (hxU : x ∈ U)
    (a : pointH R (⟨x, hxU⟩ : U) n) (f : C(U, Y)) (hf : ∀ v : U, f v = e v.val)
    (hm : Set.MapsTo f {(⟨x, hxU⟩ : U)}ᶜ {e x}ᶜ) :
    pointTransport R exc e x hx n (pointInclusion R U x hxU n a) =
      pointMap R (⟨x, hxU⟩ : U) (e x) n f hm a := by
  let j : C(U, e.source) := ⟨fun v => ⟨v.val, hU v.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : Set.MapsTo j {(⟨x, hxU⟩ : U)}ᶜ {(⟨x, hx⟩ : e.source)}ᶜ :=
    fun v hv hc => hv (by
      have h : j v = ⟨x, hx⟩ := hc
      have h' : v.val = x := congrArg (fun w : e.source => w.val) h
      exact Subtype.ext h')
  have key : pointInclusion R U x hxU n a =
      pointInclusion R e.source x hx n
        (pointMap R (⟨x, hxU⟩ : U) (⟨x, hx⟩ : e.source) n j hj a) :=
    pointMap_comp R (⟨x, hxU⟩ : U) (⟨x, hx⟩ : e.source) x n j
      ⟨Subtype.val, continuous_subtype_val⟩ hj (fun _ h he => h (Subtype.ext he)) a
  rw [key]
  unfold pointTransport
  simp only [LinearEquiv.trans_apply]
  have h1 : (LinearEquiv.ofBijective _ (exc X e.source e.open_source x hx n)).symm
      (pointInclusion R e.source x hx n
        (pointMap R (⟨x, hxU⟩ : U) (⟨x, hx⟩ : e.source) n j hj a)) =
      pointMap R (⟨x, hxU⟩ : U) (⟨x, hx⟩ : e.source) n j hj a :=
    (LinearEquiv.ofBijective _ (exc X e.source e.open_source x hx n)).symm_apply_apply _
  rw [h1]
  let k : C(e.source, e.target) :=
    ⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩
  let i : C(e.target, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hk : Set.MapsTo k {(⟨x, hx⟩ : e.source)}ᶜ {e.toHomeomorphSourceTarget ⟨x, hx⟩}ᶜ :=
    fun v hv hc => hv (e.toHomeomorphSourceTarget.injective hc)
  have hi : Set.MapsTo i {e.toHomeomorphSourceTarget ⟨x, hx⟩}ᶜ {e x}ᶜ :=
    fun v hv hc => hv (Subtype.ext hc)
  show pointMap R (e.toHomeomorphSourceTarget ⟨x, hx⟩) (e x) n i hi
      (pointMap R (⟨x, hx⟩ : e.source) (e.toHomeomorphSourceTarget ⟨x, hx⟩) n k hk
        (pointMap R (⟨x, hxU⟩ : U) (⟨x, hx⟩ : e.source) n j hj a)) = _
  rw [← pointMap_comp R (⟨x, hx⟩ : e.source) (e.toHomeomorphSourceTarget ⟨x, hx⟩) (e x) n k i
      hk hi,
    ← pointMap_comp R (⟨x, hxU⟩ : U) (⟨x, hx⟩ : e.source) (e x) n j (i.comp k) hj (hi.comp hk)]
  exact cm_pointMap_ext R _ _ _ _ _ (fun v => (hf v).symm) _ _ a

/-- A chart which agrees with a globally defined map on its source transports by that map. -/
theorem cm_pointTransport_of_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (exc : PointExcision R) (e : PartialHomeomorph X Y) (x : X)
    (hx : x ∈ e.source) (n : ℕ) (j : C(X, Y)) (hj : ∀ w ∈ e.source, e w = j w)
    (hm : Set.MapsTo j {x}ᶜ {e x}ᶜ) (b : pointH R x n) :
    pointTransport R exc e x hx n b = pointMap R x (e x) n j hm b := by
  obtain ⟨b0, rfl⟩ := (exc X e.source e.open_source x hx n).2 b
  have hm' : Set.MapsTo (j.comp ⟨Subtype.val, continuous_subtype_val⟩)
      {(⟨x, hx⟩ : e.source)}ᶜ {e x}ᶜ := fun v hv => hm (fun h => hv (Subtype.ext h))
  rw [cm_pointTransport_incl R exc e x hx n e.source subset_rfl hx b0
    (j.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun v => (hj v.val v.2).symm) hm']
  exact pointMap_comp R (⟨x, hx⟩ : e.source) x (e x) n ⟨Subtype.val, continuous_subtype_val⟩ j
    (fun _ h he => h (Subtype.ext he)) hm b0

/-- Two local product charts related by `ψ × ρ` on normal coordinates and zero slices give the
same map of point-local homology as `ψ × ρ`. -/
theorem cm_chart_natural {X X' B B' F : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [T2Space X] [T2Space X'] [T2Space B] [T2Space B'] (exc : PointExcision R)
    (e : PartialHomeomorph X (B × F)) (e' : PartialHomeomorph X' (B' × F))
    (φ : C(X, X')) (ψ : C(B, B')) (ρ : C(F, F)) (hψ : Function.Injective ψ)
    (hρ : Function.Injective ρ) (hρ0 : ρ 0 = 0)
    (z : X) (hz : z ∈ e.source) (y : B) (hez : e z = (y, 0))
    (hz' : φ z ∈ e'.source) (hez' : e' (φ z) = (ψ y, 0))
    (hnorm : ∀ w ∈ e.source, φ w ∈ e'.source → (e' (φ w)).2 = ρ (e w).2)
    (hslice : ∀ w ∈ e.source, φ w ∈ e'.source → (e w).2 = 0 → (e' (φ w)).1 = ψ (e w).1)
    (n : ℕ) (hφ : Set.MapsTo φ {z}ᶜ {φ z}ᶜ)
    (hp : Set.MapsTo (ψ.prodMap ρ) {e z}ᶜ {e' (φ z)}ᶜ) (α : pointH R z n) :
    pointTransport R exc e' (φ z) hz' n (pointMap R z (φ z) n φ hφ α) =
      pointMap R (e z) (e' (φ z)) n (ψ.prodMap ρ) hp (pointTransport R exc e z hz n α) := by
  have hSo : IsOpen (e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (e'.open_source.preimage φ.continuous)
  have hyS : ((y, 0) : B × F) ∈ e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source) := by
    rw [← hez]
    refine ⟨e.map_source hz, ?_⟩
    show φ (e.symm (e z)) ∈ e'.source
    rw [e.left_inv hz]
    exact hz'
  obtain ⟨U, V, hU, hV, hyU, h0V, hUV⟩ := isOpen_prod_iff.mp hSo y 0 hyS
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let T : Set (B × F) := U ×ˢ Metric.ball 0 ε
  have hTS : T ⊆ e.target ∩ e.symm ⁻¹' (φ ⁻¹' e'.source) := fun q hq => hUV ⟨hq.1, hεV hq.2⟩
  let O : Set X := e.source ∩ e ⁻¹' T
  have hO : IsOpen O :=
    e.continuousOn.isOpen_inter_preimage e.open_source (hU.prod Metric.isOpen_ball)
  have hzO : z ∈ O := ⟨hz, by
    show e z ∈ T
    rw [hez]
    exact ⟨hyU, Metric.mem_ball_self hε⟩⟩
  have hOs : O ⊆ e.source := Set.inter_subset_left
  have hOφ : ∀ v : O, φ v.val ∈ e'.source := fun v => by
    have h : φ (e.symm (e v.val)) ∈ e'.source := (hTS v.2.2).2
    rwa [e.left_inv v.2.1] at h
  obtain ⟨a0, rfl⟩ := (exc X O hO z hzO n).2 α
  let j : C(O, e'.source) :=
    ⟨fun v => ⟨φ v.val, hOφ v⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hj : Set.MapsTo j {(⟨z, hzO⟩ : O)}ᶜ {(⟨φ z, hz'⟩ : e'.source)}ᶜ :=
    fun v hv hc => hφ (show v.val ∈ ({z}ᶜ : Set X) from fun h => hv (Subtype.ext h))
      (congrArg Subtype.val (show j v = ⟨φ z, hz'⟩ from hc))
  have hL : pointMap R z (φ z) n φ hφ (pointInclusion R O z hzO n a0) =
      pointInclusion R e'.source (φ z) hz' n
        (pointMap R (⟨z, hzO⟩ : O) (⟨φ z, hz'⟩ : e'.source) n j hj a0) := by
    unfold pointInclusion
    rw [← pointMap_comp, ← pointMap_comp]
    rfl
  let g1 : C(O, B' × F) := ⟨fun v => e' (φ v.val),
    e'.continuousOn.comp_continuous (φ.continuous.comp continuous_subtype_val) hOφ⟩
  let g0 : C(O, B × F) := ⟨fun v => e v.val,
    e.continuousOn.comp_continuous continuous_subtype_val (fun v => v.2.1)⟩
  let f' : C(e'.source, B' × F) :=
    ⟨fun v => e' v.val, continuousOn_iff_continuous_restrict.mp e'.continuousOn⟩
  have hf' : Set.MapsTo f' {(⟨φ z, hz'⟩ : e'.source)}ᶜ {e' (φ z)}ᶜ :=
    fun v hv hc => hv (Subtype.ext (e'.injOn v.2 hz' hc))
  have hg0 : Set.MapsTo g0 {(⟨z, hzO⟩ : O)}ᶜ {e z}ᶜ :=
    fun v hv hc => hv (Subtype.ext (e.injOn v.2.1 hz hc))
  rw [hL, cm_pointTransport_incl R exc e' (φ z) hz' n e'.source subset_rfl hz' _ f'
      (fun _ => rfl) hf',
    cm_pointTransport_incl R exc e z hz n O hOs hzO a0 g0 (fun _ => rfl) hg0]
  rw [← pointMap_comp R (⟨z, hzO⟩ : O) (⟨φ z, hz'⟩ : e'.source) (e' (φ z)) n j f' hj hf',
    ← pointMap_comp R (⟨z, hzO⟩ : O) (e z) (e' (φ z)) n g0 (ψ.prodMap ρ) hg0 hp]
  have hmem : ∀ (v : O) (s : unitInterval),
      (((e v.val).1, (1 - (s : ℝ)) • (e v.val).2) : B × F) ∈ T := by
    intro v s
    have hv : e v.val ∈ T := v.2.2
    refine ⟨hv.1, ?_⟩
    have h := hv.2
    rw [Metric.mem_ball, dist_zero_right] at h ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2])]
    calc (1 - (s : ℝ)) * ‖(e v.val).2‖ ≤ 1 * ‖(e v.val).2‖ :=
          mul_le_mul_of_nonneg_right (by linarith [s.2.1]) (norm_nonneg _)
      _ < ε := by rwa [one_mul]
  have hg0c : Continuous (fun q : O × unitInterval => g0 q.1) := g0.continuous.comp continuous_fst
  let m : C(O × unitInterval, B × F) :=
    ⟨fun q => ((g0 q.1).1, (1 - (q.2 : ℝ)) • (g0 q.1).2),
      (continuous_fst.comp hg0c).prod_mk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (continuous_snd.comp hg0c))⟩
  have hmT : ∀ q, m q ∈ T := fun q => hmem q.1 q.2
  have c1 : Continuous (fun q => e.symm (m q)) :=
    e.continuousOn_symm.comp_continuous m.continuous (fun q => (hTS (hmT q)).1)
  have c2 : Continuous (fun q => e' (φ (e.symm (m q)))) :=
    e'.continuousOn.comp_continuous (φ.continuous.comp c1) (fun q => (hTS (hmT q)).2)
  let H : C(O × unitInterval, B' × F) :=
    ⟨fun q => ((e' (φ (e.symm (m q)))).1, ρ (g0 q.1).2),
      (continuous_fst.comp c2).prod_mk (ρ.continuous.comp (continuous_snd.comp hg0c))⟩
  have h0 : ∀ v : O, g1 v = H (v, 0) := by
    intro v
    have hm0 : m (v, 0) = e v.val := by
      show ((e v.val).1, (1 - ((0 : unitInterval) : ℝ)) • (e v.val).2) = e v.val
      simp
    show e' (φ v.val) = ((e' (φ (e.symm (m (v, 0))))).1, ρ (e v.val).2)
    rw [hm0, e.left_inv v.2.1]
    exact Prod.ext rfl (hnorm v.val v.2.1 (hOφ v))
  have h1 : ∀ v : O, ((ψ.prodMap ρ).comp g0) v = H (v, 1) := by
    intro v
    have hm1 : m (v, 1) = ((e v.val).1, 0) := by
      show ((e v.val).1, (1 - ((1 : unitInterval) : ℝ)) • (e v.val).2) = ((e v.val).1, 0)
      simp
    have hv : e v.val ∈ T := v.2.2
    have hT1 : (((e v.val).1, 0) : B × F) ∈ T := ⟨hv.1, Metric.mem_ball_self hε⟩
    have hw : e.symm ((e v.val).1, 0) ∈ e.source := e.map_target (hTS hT1).1
    have hew : e (e.symm ((e v.val).1, 0)) = ((e v.val).1, 0) := e.right_inv (hTS hT1).1
    have hs := hslice _ hw (hTS hT1).2 (by rw [hew])
    rw [hew] at hs
    show (ψ (e v.val).1, ρ (e v.val).2) = ((e' (φ (e.symm (m (v, 1))))).1, ρ (e v.val).2)
    rw [hm1, hs]
  have hpunct : ∀ (v : O) (t : unitInterval), v ≠ ⟨z, hzO⟩ → H (v, t) ≠ e' (φ z) := by
    intro v t hv hc
    apply hv
    apply Subtype.ext
    rw [hez'] at hc
    have hc1 : (e' (φ (e.symm (m (v, t))))).1 = ψ y := congrArg Prod.fst hc
    have hc2 : ρ (e v.val).2 = 0 := congrArg Prod.snd hc
    have h2 : (e v.val).2 = 0 := hρ (hc2.trans hρ0.symm)
    have hm2 : m (v, t) = e v.val := by
      show ((e v.val).1, (1 - (t : ℝ)) • (e v.val).2) = e v.val
      rw [h2, smul_zero]
      exact Prod.ext rfl h2.symm
    rw [hm2, e.left_inv v.2.1] at hc1
    rw [hslice v.val v.2.1 (hOφ v) h2] at hc1
    have h3 : e v.val = e z := by
      rw [hez]
      exact Prod.ext (hψ hc1) h2
    exact e.injOn v.2.1 hz h3
  have hg1 : Set.MapsTo g1 {(⟨z, hzO⟩ : O)}ᶜ {e' (φ z)}ᶜ := fun v hv hc => by
    apply hv
    apply Subtype.ext
    have h2 : φ v.val = φ z := e'.injOn (hOφ v) hz' hc
    by_contra h
    exact hφ (show v.val ∈ ({z}ᶜ : Set X) from h) h2
  exact LinearMap.congr_fun (pointMap_eq_of_homotopy R (⟨z, hzO⟩ : O) (e' (φ z)) n H g1
    ((ψ.prodMap ρ).comp g0) h0 h1 hpunct hg1 (hp.comp hg0)) a0

/-- Naturality of the inverse point cross product. -/
theorem cm_inverseCross_natural (l : RelativeShuffleLeibniz R) {B B' F F' : Type}
    [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace F] [TopologicalSpace F']
    (ψ : C(B, B')) (ρ : C(F, F')) (y : B) (y' : B') (v : F) (v' : F') (w : B × F) (w' : B' × F')
    (hw : w = (y, v)) (hw' : w' = (y', v')) (N m k : ℕ) (hN : N = m + k)
    (hb : Function.Bijective (pointCross R l y v m k))
    (hb' : Function.Bijective (pointCross R l y' v' m k))
    (hψ : Set.MapsTo ψ {y}ᶜ {y'}ᶜ) (hρ : Set.MapsTo ρ {v}ᶜ {v'}ᶜ)
    (hp : Set.MapsTo (ψ.prodMap ρ) {w}ᶜ {w'}ᶜ) (a : pointH R y m) (nn : pointH R v k) :
    pointMap R w w' N (ψ.prodMap ρ) hp
        ((NormalProduct.inverseCross R l w y v hw N m k hN hb).symm (a ⊗ₜ[R] nn)) =
      (NormalProduct.inverseCross R l w' y' v' hw' N m k hN hb').symm
        (pointMap R y y' m ψ hψ a ⊗ₜ[R] pointMap R v v' k ρ hρ nn) := by
  subst hw hw' hN
  exact pointCross_natural R l y v y' v' ψ ρ hψ hρ hp m k a nn

/-- The commutative square between chart transport, inverse cross product and `φ`, `ψ`, `ρ`. -/
theorem cm_cross_square {X X' B B' F : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace B] [TopologicalSpace B'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [T2Space X] [T2Space X'] [T2Space B] [T2Space B'] (exc : PointExcision R)
    (l : RelativeShuffleLeibniz R)
    (e : PartialHomeomorph X (B × F)) (e' : PartialHomeomorph X' (B' × F))
    (φ : C(X, X')) (ψ : C(B, B')) (ρ : C(F, F)) (hψ : Function.Injective ψ)
    (hρ : Function.Injective ρ) (hρ0 : ρ 0 = 0)
    (z : X) (hz : z ∈ e.source) (y : B) (hez : e z = (y, 0))
    (z' : X') (hφz : φ z = z') (hz' : z' ∈ e'.source) (y' : B') (hψy : ψ y = y')
    (hez' : e' z' = (y', 0))
    (hnorm : ∀ w ∈ e.source, φ w ∈ e'.source → (e' (φ w)).2 = ρ (e w).2)
    (hslice : ∀ w ∈ e.source, φ w ∈ e'.source → (e w).2 = 0 → (e' (φ w)).1 = ψ (e w).1)
    (N m k : ℕ) (hN : N = m + k)
    (hb : Function.Bijective (pointCross R l y (0 : F) m k))
    (hb' : Function.Bijective (pointCross R l y' (0 : F) m k))
    (hφ : Set.MapsTo φ {z}ᶜ {z'}ᶜ) (hψm : Set.MapsTo ψ {y}ᶜ {y'}ᶜ)
    (hρm : Set.MapsTo ρ {(0 : F)}ᶜ {(0 : F)}ᶜ) (a : pointH R y m) (nn : pointH R (0 : F) k) :
    pointMap R z z' N φ hφ ((pointTransport R exc e z hz N).symm
        ((NormalProduct.inverseCross R l (e z) y 0 hez N m k hN hb).symm (a ⊗ₜ[R] nn))) =
      (pointTransport R exc e' z' hz' N).symm
        ((NormalProduct.inverseCross R l (e' z') y' 0 hez' N m k hN hb').symm
          (pointMap R y y' m ψ hψm a ⊗ₜ[R] pointMap R (0 : F) 0 k ρ hρm nn)) := by
  subst hφz hψy
  have hp : Set.MapsTo (ψ.prodMap ρ) {e z}ᶜ {e' (φ z)}ᶜ := by
    intro q hq hc
    apply hq
    show q = e z
    have hc' : (ψ.prodMap ρ) q = e' (φ z) := hc
    rw [hez'] at hc'
    rw [hez]
    exact Prod.ext (hψ (congrArg Prod.fst hc'))
      (hρ ((congrArg Prod.snd hc').trans hρ0.symm))
  rw [LinearEquiv.eq_symm_apply,
    cm_chart_natural R exc e e' φ ψ ρ hψ hρ hρ0 z hz y hez hz' hez' hnorm hslice N hφ hp,
    LinearEquiv.apply_symm_apply]
  exact cm_inverseCross_natural R l ψ ρ y (ψ y) 0 0 (e z) (e' (φ z)) hez hez' N m k hN hb hb'
    hψm hρm hp a nn

private theorem cm_unit_transfer (l : RelativeShuffleLeibniz R) {U W V : Type}
    [TopologicalSpace U] [TopologicalSpace W] [TopologicalSpace V] [T2Space W] [T2Space V]
    (v : V) (ε : pointH R v 0)
    (hε : ∀ (x : W) (n : ℕ) (a : pointH R x n) (i : C(W, W × V))
      (_ : ∀ z, i z = (z, v)) (hi : Set.MapsTo i {x}ᶜ {(x, v)}ᶜ),
      pointCross R l x v n 0 (a ⊗ₜ[R] ε) = pointMap R x (x, v) n i hi a)
    (i : C(U, W)) (hi : Topology.IsOpenEmbedding i) (x : U) (n : ℕ) (a : pointH R x n)
    (j : C(U, U × V)) (hj : ∀ z, j z = (z, v)) (hm : Set.MapsTo j {x}ᶜ {(x, v)}ᶜ) :
    pointMap R x (x, v) n j hm a = pointCross R l x v n 0 (a ⊗ₜ[R] ε) := by
  let I : C(U × V, W × V) := i.prodMap (ContinuousMap.id V)
  have hI : Topology.IsOpenEmbedding I := hi.prodMap Topology.IsOpenEmbedding.id
  have him : Set.MapsTo i {x}ᶜ {i x}ᶜ := fun z hz hc => hz (hi.injective hc)
  have hvm : Set.MapsTo (ContinuousMap.id V) {v}ᶜ {v}ᶜ := fun z hz => hz
  have hIm : Set.MapsTo I {(x, v)}ᶜ {(i x, v)}ᶜ := fun z hz hc => hz (hI.injective hc)
  let J : C(W, W × V) := ⟨fun z => (z, v), continuous_id.prod_mk continuous_const⟩
  have hJ : Set.MapsTo J {i x}ᶜ {(i x, v)}ᶜ := fun z hz hc => hz (congrArg Prod.fst (show (z, v) = (i x, v) from hc))
  apply (pointMap_bijective R I hI (x, v) (i x, v) rfl n hIm).1
  have e1 := pointCross_natural R l x v (i x) v i (ContinuousMap.id V) him hvm hIm n 0 a ε
  rw [cm_pointMap_id R v 0 (ContinuousMap.id V) (fun _ => rfl) hvm ε] at e1
  rw [hε (i x) n (pointMap R x (i x) n i him a) J (fun _ => rfl) hJ] at e1
  refine Eq.trans ?_ e1.symm
  rw [← pointMap_comp R x (x, v) (i x, v) n j I hm hIm,
    ← pointMap_comp R x (i x) (i x, v) n i J him hJ]
  exact cm_pointMap_ext R _ _ _ _ _
    (fun z => by
      show (i (j z).1, (j z).2) = (i z, v)
      rw [hj z]) _ _ a

/-- A common unit of the point cross product on a one-point factor, for two spaces. -/
theorem cm_exists_unit (l : RelativeShuffleLeibniz R) {U₁ U₂ V : Type}
    [TopologicalSpace U₁] [TopologicalSpace U₂] [TopologicalSpace V] [T2Space U₁] [T2Space U₂]
    [T2Space V] [Subsingleton V] (v : V) (k : ℕ) (hk : k = 0) :
    ∃ ε : pointH R v k,
      (∀ (x : U₁) (w : U₁ × V) (hw : w = (x, v)) (m : ℕ) (hr : m = m + k)
        (hb : Function.Bijective (pointCross R l x v m k)) (j : C(U₁, U₁ × V))
        (_ : ∀ z, j z = (z, v)) (hm : Set.MapsTo j {x}ᶜ {w}ᶜ) (a : pointH R x m),
        pointMap R x w m j hm a =
          (NormalProduct.inverseCross R l w x v hw m m k hr hb).symm (a ⊗ₜ[R] ε)) ∧
      (∀ (x : U₂) (w : U₂ × V) (hw : w = (x, v)) (m : ℕ) (hr : m = m + k)
        (hb : Function.Bijective (pointCross R l x v m k)) (j : C(U₂, U₂ × V))
        (_ : ∀ z, j z = (z, v)) (hm : Set.MapsTo j {x}ᶜ {w}ᶜ) (a : pointH R x m),
        pointMap R x w m j hm a =
          (NormalProduct.inverseCross R l w x v hw m m k hr hb).symm (a ⊗ₜ[R] ε)) := by
  subst hk
  obtain ⟨ε, hε⟩ := exists_pointCross_unit R l (X := U₁ ⊕ U₂) v
  refine ⟨ε, ?_, ?_⟩
  · intro x w hw m hr hb j hj hm a
    subst hw
    exact cm_unit_transfer R l v ε hε ⟨Sum.inl, continuous_inl⟩ Topology.IsOpenEmbedding.inl x m a j hj hm
  · intro x w hw m hr hb j hj hm a
    subst hw
    exact cm_unit_transfer R l v ε hε ⟨Sum.inr, continuous_inr⟩ Topology.IsOpenEmbedding.inr x m a j hj hm

/-- A chart of the form `w ↦ (w, 0)` with one-point normal factor splits a class as
`b ⊗ unit`. -/
theorem cm_transport_unit {B F : Type} [TopologicalSpace B] [TopologicalSpace F] [Zero F]
    [T2Space B] [T2Space F] (exc : PointExcision R) (l : RelativeShuffleLeibniz R)
    (e : PartialHomeomorph B (B × F)) (y : B) (hy : y ∈ e.source)
    (he : ∀ w ∈ e.source, e w = (w, 0)) (hez : e y = (y, 0)) (m k : ℕ) (hN : m = m + k)
    (hb : Function.Bijective (pointCross R l y (0 : F) m k)) (ε : pointH R (0 : F) k)
    (hε : ∀ (w : B × F) (hw : w = (y, 0)) (m : ℕ) (hr : m = m + k)
      (hb : Function.Bijective (pointCross R l y (0 : F) m k)) (j : C(B, B × F))
      (_ : ∀ z, j z = (z, 0)) (hm : Set.MapsTo j {y}ᶜ {w}ᶜ) (a : pointH R y m),
      pointMap R y w m j hm a =
        (NormalProduct.inverseCross R l w y 0 hw m m k hr hb).symm (a ⊗ₜ[R] ε))
    (b : pointH R y m) :
    (pointTransport R exc e y hy m).symm
      ((NormalProduct.inverseCross R l (e y) y 0 hez m m k hN hb).symm (b ⊗ₜ[R] ε)) = b := by
  rw [LinearEquiv.symm_apply_eq]
  let j : C(B, B × F) := ⟨fun w => (w, 0), continuous_id.prod_mk continuous_const⟩
  have hm : Set.MapsTo j {y}ᶜ {e y}ᶜ :=
    fun w hw hc => hw (congrArg Prod.fst (show (w, (0 : F)) = (y, 0) from hc.trans hez))
  rw [cm_pointTransport_of_eq R exc e y hy m j he hm]
  exact (hε (e y) hez m hN hb j (fun _ => rfl) hm b).symm

end Abstract

section Geometry
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) {I J : Finset ι}

private theorem cm_mem_extraZero {w : A.charts.space J} (h : added A.charts I J w = 0) :
    w ∈ extraZero A.charts I J :=
  fun a ha => congrFun h ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩

private theorem cm_foot_unique {y : A.charts.space J} {x x' : A.charts.space I}
    (h : Foot A.transitions I J y x) (h' : Foot A.transitions I J y x') : x = x' := by
  obtain ⟨_, _, h1⟩ := h
  obtain ⟨_, _, h2⟩ := h'
  exact h1.symm.trans h2

variable {A} {y : A.Regular I} {z : A.Regular J}

private theorem cm_model_bd (c : NormalModel A I J y z) :
    z.val ∈ A.charts.bd J ↔ y.val ∈ A.charts.bd I := by
  have b := c.boundary z c.atSource
  rw [c.atPoint] at b
  exact b

private theorem cm_edge_apply (c : NormalModel A I J y z) (hz : z.val ∈ A.charts.bd J)
    (w : BoundaryRegular A J) (hw : w ∈ (c.edgeAt hz).source) :
    w.val ∈ c.chart.source ∧ ((c.edgeAt hz) w).1.val = (c.chart w.val).1 ∧
      ((c.edgeAt hz) w).2 = (c.chart w.val).2 := by
  have h := c.edgeAtEq hz w hw
  exact ⟨(c.edgeAtSource hz w).1 hw, congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem cm_edge_at (c : NormalModel A I J y z) (hy : y.val ∈ A.charts.bd I)
    (hz : z.val ∈ A.charts.bd J) :
    (⟨z, hz⟩ : BoundaryRegular A J) ∈ (c.edgeAt hz).source ∧
      (c.edgeAt hz) ⟨z, hz⟩ = ((⟨y, hy⟩ : BoundaryRegular A I), (0 : E A.lab (J \ I))) := by
  have he : (⟨z, hz⟩ : BoundaryRegular A J) ∈ (c.edgeAt hz).source :=
    (c.edgeAtSource hz _).2 c.atSource
  refine ⟨he, ?_⟩
  obtain ⟨_, h1, h2⟩ := cm_edge_apply c hz _ he
  rw [c.atPoint] at h1 h2
  exact Prod.ext (Subtype.ext h1) h2

private theorem cm_model_self {y : A.Regular I} (c : NormalModel A I I y y) (w : A.Regular I)
    (hw : w ∈ c.chart.source) : c.chart w = (w, 0) := by
  have : Subsingleton (E A.lab (I \ I)) := ⟨fun a b => funext fun i => absurd i.2 (by simp)⟩
  have hz : w.val ∈ extraZero A.charts I I := fun a ha => absurd a.2 ha
  have h1 := (A.compatible.1 I _ _).1 (c.slice w hw hz)
  exact Prod.ext (Subtype.ext h1) (Subsingleton.elim _ _)

end Geometry

section Laws
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (R : Type) [CommRing R]

theorem cm_independent : NormalComparisonIndependent A R := by
  intro u I J h y z p c c'
  have hC : ∀ (a : chartLine A I y R) (nn : ObsLine A.lab (J \ I) R),
      (chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm (a ⊗ₜ[R] nn) =
        (chartDecomposition A R u.toNormalProductLaws I J h y z p c').symm (a ⊗ₜ[R] nn) := by
    intro a nn
    have hslice : ∀ w ∈ c.chart.source, w ∈ c'.chart.source → (c.chart w).2 = 0 →
        (c'.chart w).1 = (c.chart w).1 := by
      intro w hw hw' h0
      have hz0 : w.val ∈ extraZero A.charts I J :=
        cm_mem_extraZero A ((c.normal w hw).symm.trans h0)
      exact Subtype.ext (cm_foot_unique A (c'.slice w hw' hz0) (c.slice w hw hz0))
    have hρm : Set.MapsTo (ContinuousMap.id (E A.lab (J \ I))) {0}ᶜ {0}ᶜ := fun _ h => h
    by_cases hy : y.val ∈ A.charts.bd I
    · have hz : z.val ∈ A.charts.bd J := (cm_model_bd c).2 hy
      obtain ⟨he, heq⟩ := cm_edge_at c hy hz
      obtain ⟨he', heq'⟩ := cm_edge_at c' hy hz
      rw [chartDecomposition_symm_boundary A R u.toNormalProductLaws I J h y z p c hy hz he heq
          (regDim_split_boundary A I J h y hy) a nn,
        chartDecomposition_symm_boundary A R u.toNormalProductLaws I J h y z p c' hy hz he' heq'
          (regDim_split_boundary A I J h y hy) a nn]
      refine congrArg _ ?_
      have hz1 : Set.MapsTo (ContinuousMap.id (BoundaryRegular A J)) {⟨z, hz⟩}ᶜ {⟨z, hz⟩}ᶜ :=
        fun _ h => h
      have hy1 : Set.MapsTo (ContinuousMap.id (BoundaryRegular A I)) {⟨y, hy⟩}ᶜ {⟨y, hy⟩}ᶜ :=
        fun _ h => h
      have sq := cm_cross_square R u.excision u.leibniz (c.edgeAt hz) (c'.edgeAt hz)
        (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.id _) Function.injective_id
        Function.injective_id rfl ⟨z, hz⟩ he ⟨y, hy⟩ heq ⟨z, hz⟩ rfl he' ⟨y, hy⟩ rfl heq'
        (fun w hw hw' => by
          obtain ⟨s, _, h2⟩ := cm_edge_apply c hz w hw
          obtain ⟨s', _, h2'⟩ := cm_edge_apply c' hz w hw'
          show ((c'.edgeAt hz) w).2 = ((c.edgeAt hz) w).2
          rw [h2, h2']
          exact (c'.normal _ s').trans (c.normal _ s).symm)
        (fun w hw hw' h0 => by
          obtain ⟨s, h1, h2⟩ := cm_edge_apply c hz w hw
          obtain ⟨s', h1', _⟩ := cm_edge_apply c' hz w hw'
          show ((c'.edgeAt hz) w).1 = ((c.edgeAt hz) w).1
          apply Subtype.ext
          rw [h1, h1']
          exact hslice _ s s' (h2.symm.trans h0))
        (regDim A J - 1) (regDim A I - 1) (dimE A.lab (J \ I))
        (regDim_split_boundary A I J h y hy) (u.boundary I J h y z p c hy)
        (u.boundary I J h y z p c' hy) hz1 hy1 hρm ((eqToHom (chartLine_of_bd A I y hy R)).hom a) nn
      rw [cm_pointMap_id R _ _ _ (fun _ => rfl), cm_pointMap_id R _ _ _ (fun _ => rfl),
        cm_pointMap_id R _ _ _ (fun _ => rfl)] at sq
      exact sq
    · have hz : z.val ∉ A.charts.bd J := mt (cm_model_bd c).1 hy
      rw [chartDecomposition_symm_interior A R u.toNormalProductLaws I J h y z p c hy hz
          (regDim_split A I J h y) a nn,
        chartDecomposition_symm_interior A R u.toNormalProductLaws I J h y z p c' hy hz
          (regDim_split A I J h y) a nn]
      refine congrArg _ ?_
      have hz1 : Set.MapsTo (ContinuousMap.id (A.Regular J)) {z}ᶜ {z}ᶜ := fun _ h => h
      have hy1 : Set.MapsTo (ContinuousMap.id (A.Regular I)) {y}ᶜ {y}ᶜ := fun _ h => h
      have sq := cm_cross_square R u.excision u.leibniz c.chart c'.chart
        (ContinuousMap.id _) (ContinuousMap.id _) (ContinuousMap.id _) Function.injective_id
        Function.injective_id rfl z c.atSource y c.atPoint z rfl c'.atSource y rfl c'.atPoint
        (fun w hw hw' => (c'.normal w hw').trans (c.normal w hw).symm) hslice
        (regDim A J) (regDim A I) (dimE A.lab (J \ I)) (regDim_split A I J h y)
        (u.interior I J h y z p c hy) (u.interior I J h y z p c' hy) hz1 hy1 hρm
        ((eqToHom (chartLine_of_not_bd A I y hy R)).hom a) nn
      rw [cm_pointMap_id R _ _ _ (fun _ => rfl), cm_pointMap_id R _ _ _ (fun _ => rfl),
        cm_pointMap_id R _ _ _ (fun _ => rfl)] at sq
      exact sq
  have key : ∀ f, normalExtension A R u.toNormalProductLaws I J h y z p c f =
      normalExtension A R u.toNormalProductLaws I J h y z p c' f := by
    intro f
    refine LinearMap.ext fun o => ?_
    show (chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm
        (TensorProduct.map f LinearMap.id (obsDecomposition A R u.toNormalProductLaws I J h o)) =
      (chartDecomposition A R u.toNormalProductLaws I J h y z p c').symm
        (TensorProduct.map f LinearMap.id (obsDecomposition A R u.toNormalProductLaws I J h o))
    induction (TensorProduct.map f LinearMap.id
        (obsDecomposition A R u.toNormalProductLaws I J h o)) using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a nn => exact hC a nn
    | add s t hs ht => simp only [map_add, hs, ht]
  unfold NormalComparison
  congr 1
  exact LinearEquiv.ext key

theorem cm_equivariant : NormalComparisonEquivariant A R := by
  intro u I J h y z p c g p' c' f
  have hnorm : ∀ w ∈ c.chart.source, regCont A J g w ∈ c'.chart.source →
      (c'.chart (regCont A J g w)).2 =
        rhoMap A.lab (J \ I) (gammaCompl A.lab h g) (c.chart w).2 := by
    intro w hw hw'
    rw [c'.normal _ hw', c.normal _ hw]
    funext b
    exact A.charts.coord_act J ⟨b.val, (Finset.mem_sdiff.1 b.2).1⟩ g w.val
  have hslice : ∀ w ∈ c.chart.source, regCont A J g w ∈ c'.chart.source → (c.chart w).2 = 0 →
      (c'.chart (regCont A J g w)).1 = regCont A I (gammaRes A.lab h g) (c.chart w).1 := by
    intro w hw hw' h0
    have hz0 : w.val ∈ extraZero A.charts I J :=
      cm_mem_extraZero A ((c.normal w hw).symm.trans h0)
    have hz1 : (regCont A J g w).val ∈ extraZero A.charts I J := by
      apply cm_mem_extraZero A
      rw [← c'.normal _ hw', hnorm w hw hw', h0]
      exact map_zero (rhoI A.lab (J \ I) (gammaCompl A.lab h g))
    exact Subtype.ext (cm_foot_unique A (c'.slice _ hw' hz1)
      (Foot.act A.transitions h (c.slice w hw hz0) g))
  have hρ0 : rhoMap A.lab (J \ I) (gammaCompl A.lab h g) 0 = 0 :=
    map_zero (rhoI A.lab (J \ I) (gammaCompl A.lab h g))
  have hC : ∀ (a : chartLine A I y R) (nn : ObsLine A.lab (J \ I) R),
      chartTransport A R J z g
          ((chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm (a ⊗ₜ[R] nn)) =
        (chartDecomposition A R u.toNormalProductLaws I J h
            (A.regularAct I (gammaRes A.lab h g) y) (A.regularAct J g z) p' c').symm
          (chartTransport A R I y (gammaRes A.lab h g) a ⊗ₜ[R]
            (obsLineAction (R := R) A.lab (J \ I) (gammaCompl A.lab h g)).hom nn) := by
    intro a nn
    by_cases hy : y.val ∈ A.charts.bd I
    · have hz : z.val ∈ A.charts.bd J := (cm_model_bd c).2 hy
      have hy' : (A.regularAct I (gammaRes A.lab h g) y).val ∈ A.charts.bd I :=
        (regularAct_mem_bd_iff A I y _).mpr hy
      have hz' : (A.regularAct J g z).val ∈ A.charts.bd J := (regularAct_mem_bd_iff A J z g).mpr hz
      obtain ⟨he, heq⟩ := cm_edge_at c hy hz
      obtain ⟨he', heq'⟩ := cm_edge_at c' hy' hz'
      rw [chartDecomposition_symm_boundary A R u.toNormalProductLaws I J h y z p c hy hz he heq
          (regDim_split_boundary A I J h y hy) a nn,
        chartDecomposition_symm_boundary A R u.toNormalProductLaws I J h _ _ p' c' hy' hz' he' heq'
          (regDim_split_boundary A I J h _ hy'),
        chartTransport_of_bd A R J z hz g, chartTransport_of_bd A R I y hy]
      simp only [LinearMap.comp_apply, eqToHom_cancel]
      refine congrArg _ ?_
      exact cm_cross_square R u.excision u.leibniz (c.edgeAt hz) (c'.edgeAt hz') (bdCont A J g)
        (bdCont A I (gammaRes A.lab h g)) (rhoMap A.lab (J \ I) (gammaCompl A.lab h g))
        (bdCont_injective A I _) (rhoMap_injective A.lab (J \ I) _) hρ0 ⟨z, hz⟩ he ⟨y, hy⟩ heq
        ⟨A.regularAct J g z, hz'⟩ rfl he' ⟨A.regularAct I (gammaRes A.lab h g) y, hy'⟩ rfl heq'
        (fun w hw hw' => by
          obtain ⟨s, _, h2⟩ := cm_edge_apply c hz w hw
          obtain ⟨s', _, h2'⟩ := cm_edge_apply c' hz' _ hw'
          rw [h2, h2']
          exact hnorm w.val s s')
        (fun w hw hw' h0 => by
          obtain ⟨s, h1, h2⟩ := cm_edge_apply c hz w hw
          obtain ⟨s', h1', _⟩ := cm_edge_apply c' hz' _ hw'
          apply Subtype.ext
          rw [h1']
          show (c'.chart (regCont A J g w.val)).1 =
            regCont A I (gammaRes A.lab h g) ((c.edgeAt hz) w).1.val
          rw [h1]
          exact hslice w.val s s' (h2.symm.trans h0))
        (regDim A J - 1) (regDim A I - 1) (dimE A.lab (J \ I))
        (regDim_split_boundary A I J h y hy) (u.boundary I J h y z p c hy)
        (u.boundary I J h _ _ p' c' hy') (bdCont_mapsTo_any A J z hz g)
        (bdCont_mapsTo_any A I y hy _) (rhoMap_mapsTo A.lab (J \ I) _) _ nn
    · have hz : z.val ∉ A.charts.bd J := mt (cm_model_bd c).1 hy
      have hy' : (A.regularAct I (gammaRes A.lab h g) y).val ∉ A.charts.bd I :=
        (regularAct_mem_bd_iff A I y _).not.mpr hy
      have hz' : (A.regularAct J g z).val ∉ A.charts.bd J :=
        (regularAct_mem_bd_iff A J z g).not.mpr hz
      rw [chartDecomposition_symm_interior A R u.toNormalProductLaws I J h y z p c hy hz
          (regDim_split A I J h y) a nn,
        chartDecomposition_symm_interior A R u.toNormalProductLaws I J h _ _ p' c' hy' hz'
          (regDim_split A I J h (A.regularAct I (gammaRes A.lab h g) y)),
        chartTransport_of_not_bd A R J z hz g, chartTransport_of_not_bd A R I y hy]
      simp only [LinearMap.comp_apply, eqToHom_cancel]
      refine congrArg _ ?_
      exact cm_cross_square R u.excision u.leibniz c.chart c'.chart (regCont A J g)
        (regCont A I (gammaRes A.lab h g)) (rhoMap A.lab (J \ I) (gammaCompl A.lab h g))
        (regCont_injective A I _) (rhoMap_injective A.lab (J \ I) _) hρ0 z c.atSource y c.atPoint
        _ rfl c'.atSource _ rfl c'.atPoint hnorm hslice (regDim A J) (regDim A I)
        (dimE A.lab (J \ I)) (regDim_split A I J h y) (u.interior I J h y z p c hy)
        (u.interior I J h _ _ p' c' hy') (regCont_mapsTo_any A J z g)
        (regCont_mapsTo_any A I y _) (rhoMap_mapsTo A.lab (J \ I) _) _ nn
  have hO : ∀ (g : Gamma A.lab J) (a : ObsLine A.lab I R) (nn : ObsLine A.lab (J \ I) R),
      (obsLineAction (R := R) A.lab J g).hom
          ((obsDecomposition A R u.toNormalProductLaws I J h).symm (a ⊗ₜ[R] nn)) =
        (obsDecomposition A R u.toNormalProductLaws I J h).symm
          ((obsLineAction (R := R) A.lab I (gammaRes A.lab h g)).hom a ⊗ₜ[R]
            (obsLineAction (R := R) A.lab (J \ I) (gammaCompl A.lab h g)).hom nn) := by
    intro g a nn
    let κ : C(E A.lab J, E A.lab I × E A.lab (J \ I)) :=
      ⟨NormalProduct.coordinates A.lab h, (NormalProduct.coordinates A.lab h).continuous⟩
    have hκ : Set.MapsTo κ {0}ᶜ {NormalProduct.coordinates A.lab h 0}ᶜ :=
      fun v hv hc => hv ((NormalProduct.coordinates A.lab h).injective hc)
    let ψ := rhoMap A.lab I (gammaRes A.lab h g)
    let ρ := rhoMap A.lab (J \ I) (gammaCompl A.lab h g)
    have hp : Set.MapsTo (ψ.prodMap ρ) {NormalProduct.coordinates A.lab h 0}ᶜ
        {NormalProduct.coordinates A.lab h 0}ᶜ := by
      intro q hq hc
      apply hq
      have hc' : (ψ.prodMap ρ) q = NormalProduct.coordinates A.lab h 0 := hc
      rw [NormalProduct.coordinates_zero] at hc'
      show q = NormalProduct.coordinates A.lab h 0
      rw [NormalProduct.coordinates_zero]
      refine Prod.ext (rhoMap_injective A.lab I (gammaRes A.lab h g) ?_)
        (rhoMap_injective A.lab (J \ I) (gammaCompl A.lab h g) ?_)
      · exact (congrArg Prod.fst hc').trans
          (map_zero (rhoI A.lab I (gammaRes A.lab h g))).symm
      · exact (congrArg Prod.snd hc').trans
          (map_zero (rhoI A.lab (J \ I) (gammaCompl A.lab h g))).symm
    have hcomm : ∀ e, (κ.comp (rhoMap A.lab J g)) e = ((ψ.prodMap ρ).comp κ) e :=
      fun e => Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)
    let pH := HA.pointHomeomorph R (NormalProduct.coordinates A.lab h) 0 (dimE A.lab J)
    let iC := NormalProduct.inverseCross R u.leibniz (NormalProduct.coordinates A.lab h 0)
      (0 : E A.lab I) (0 : E A.lab (J \ I)) (NormalProduct.coordinates_zero A.lab h) (dimE A.lab J)
      (dimE A.lab I) (dimE A.lab (J \ I)) (NormalProduct.sum_dim A.lab h) (u.obs I J h)
    show (obsLineAction (R := R) A.lab J g).hom (pH.symm (iC.symm (a ⊗ₜ[R] nn))) =
      pH.symm (iC.symm ((obsLineAction (R := R) A.lab I (gammaRes A.lab h g)).hom a ⊗ₜ[R]
        (obsLineAction (R := R) A.lab (J \ I) (gammaCompl A.lab h g)).hom nn))
    refine (LinearEquiv.eq_symm_apply pH).mpr ?_
    set x := pH.symm (iC.symm (a ⊗ₜ[R] nn)) with hx
    have hx' : pointMap R (0 : E A.lab J) (NormalProduct.coordinates A.lab h 0) (dimE A.lab J)
        κ hκ x = iC.symm (a ⊗ₜ[R] nn) := pH.apply_symm_apply _
    show pointMap R (0 : E A.lab J) (NormalProduct.coordinates A.lab h 0) (dimE A.lab J) κ hκ
      (pointMap R (0 : E A.lab J) 0 (dimE A.lab J) (rhoMap A.lab J g)
        (rhoMap_mapsTo A.lab J g) x) = _
    rw [← pointMap_comp R (0 : E A.lab J) 0 (NormalProduct.coordinates A.lab h 0) (dimE A.lab J)
        (rhoMap A.lab J g) κ (rhoMap_mapsTo A.lab J g) hκ,
      cm_pointMap_ext R _ _ _ _ ((ψ.prodMap ρ).comp κ) hcomm _ (hp.comp hκ),
      pointMap_comp R (0 : E A.lab J) (NormalProduct.coordinates A.lab h 0)
        (NormalProduct.coordinates A.lab h 0) (dimE A.lab J) κ (ψ.prodMap ρ) hκ hp, hx']
    exact cm_inverseCross_natural R u.leibniz ψ ρ 0 0 0 0 _ _
      (NormalProduct.coordinates_zero A.lab h) (NormalProduct.coordinates_zero A.lab h)
      (dimE A.lab J) (dimE A.lab I) (dimE A.lab (J \ I)) (NormalProduct.sum_dim A.lab h)
      (u.obs I J h) (u.obs I J h) (rhoMap_mapsTo A.lab I _) (rhoMap_mapsTo A.lab (J \ I) _) hp a nn
  have key : ∀ f0, homTransport A R J z g
        (normalExtension A R u.toNormalProductLaws I J h y z p c f0) =
      normalExtension A R u.toNormalProductLaws I J h (A.regularAct I (gammaRes A.lab h g) y)
        (A.regularAct J g z) p' c' (homTransport A R I y (gammaRes A.lab h g) f0) := by
    intro f0
    refine LinearMap.ext fun o => ?_
    obtain ⟨t, rfl⟩ := (obsDecomposition A R u.toNormalProductLaws I J h).symm.surjective o
    show chartTransport A R J z g
        ((chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm
          (TensorProduct.map f0 LinearMap.id (obsDecomposition A R u.toNormalProductLaws I J h
            ((obsLineAction (R := R) A.lab J g⁻¹).hom
              ((obsDecomposition A R u.toNormalProductLaws I J h).symm t))))) =
      (chartDecomposition A R u.toNormalProductLaws I J h
          (A.regularAct I (gammaRes A.lab h g) y) (A.regularAct J g z) p' c').symm
        (TensorProduct.map (homTransport A R I y (gammaRes A.lab h g) f0) LinearMap.id
          (obsDecomposition A R u.toNormalProductLaws I J h
            ((obsDecomposition A R u.toNormalProductLaws I J h).symm t)))
    rw [LinearEquiv.apply_symm_apply]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a nn =>
      rw [hO g⁻¹, LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.id_apply, hC]
      have e1 : gammaRes A.lab h g⁻¹ = (gammaRes A.lab h g)⁻¹ := map_inv _ _
      have e2 : gammaCompl A.lab h g⁻¹ = (gammaCompl A.lab h g)⁻¹ := rfl
      rw [e1, e2]
      have e3 : (obsLineAction (R := R) A.lab (J \ I) (gammaCompl A.lab h g)).hom
          ((obsLineAction (R := R) A.lab (J \ I) (gammaCompl A.lab h g)⁻¹).hom nn) = nn := by
        have hm := obsLineAction_mul (R := R) A.lab (J \ I) (gammaCompl A.lab h g)
          (gammaCompl A.lab h g)⁻¹
        rw [mul_inv_cancel, obsLineAction_one] at hm
        exact (congrArg (fun m => m.hom nn) hm).symm
      rw [e3]
      rfl
  unfold NormalComparison
  rw [LinearEquiv.symm_apply_eq]
  show homTransport A R J z g f =
    normalExtension A R u.toNormalProductLaws I J h (A.regularAct I (gammaRes A.lab h g) y)
      (A.regularAct J g z) p' c' (homTransport A R I y (gammaRes A.lab h g)
        ((LinearEquiv.ofBijective _ (u.extension_bijective I J h y z p c)).symm f))
  rw [← key]
  congr 1
  exact ((LinearEquiv.ofBijective _ (u.extension_bijective I J h y z p c)).apply_symm_apply f).symm

theorem cm_identity : NormalComparisonId A R := by
  intro u I y p c
  have : Subsingleton (E A.lab (I \ I)) := ⟨fun a b => funext fun i => absurd i.2 (by simp)⟩
  have hk : dimE A.lab (I \ I) = 0 := by
    unfold dimE
    rw [Finset.sdiff_self]
    rfl
  have key : ∀ f, normalExtension A R u.toNormalProductLaws I I (le_refl I) y y p c f = f := by
    intro f
    refine LinearMap.ext fun o => ?_
    let j : C(E A.lab I, E A.lab I × E A.lab (I \ I)) :=
      ⟨fun w => (w, 0), continuous_id.prod_mk continuous_const⟩
    have hc : ∀ w, NormalProduct.coordinates A.lab (le_refl I) w = j w :=
      fun w => Prod.ext (funext fun _ => rfl) (Subsingleton.elim _ _)
    have hjm : Set.MapsTo j {0}ᶜ {NormalProduct.coordinates A.lab (le_refl I) 0}ᶜ :=
      fun w hw h' => hw (congrArg Prod.fst
        (show j w = j 0 from h'.trans (hc 0)))
    have finish : ∀ ε : ObsLine A.lab (I \ I) R,
        (∀ (x : E A.lab I) (w : E A.lab I × E A.lab (I \ I)) (hw : w = (x, 0)) (m : ℕ)
          (hr : m = m + dimE A.lab (I \ I))
          (hb : Function.Bijective (HA.pointCross R u.leibniz x (0 : E A.lab (I \ I)) m
            (dimE A.lab (I \ I)))) (j : C(E A.lab I, E A.lab I × E A.lab (I \ I)))
          (_ : ∀ z, j z = (z, 0)) (hm : Set.MapsTo j {x}ᶜ {w}ᶜ) (a : HA.pointH R x m),
          HA.pointMap R x w m j hm a =
            (NormalProduct.inverseCross R u.leibniz w x 0 hw m m (dimE A.lab (I \ I)) hr hb).symm
              (a ⊗ₜ[R] ε)) →
        (∀ b : chartLine A I y R,
          (chartDecomposition A R u.toNormalProductLaws I I (le_refl I) y y p c).symm
            (b ⊗ₜ[R] ε) = b) →
        normalExtension A R u.toNormalProductLaws I I (le_refl I) y y p c f o = f o := by
      intro ε hObs hC
      have hO : obsDecomposition A R u.toNormalProductLaws I I (le_refl I) o = o ⊗ₜ[R] ε := by
        unfold obsDecomposition
        rw [LinearEquiv.trans_apply, ← LinearEquiv.eq_symm_apply]
        refine Eq.trans ?_ (hObs 0 _ (NormalProduct.coordinates_zero A.lab (le_refl I))
          (dimE A.lab I) (NormalProduct.sum_dim A.lab (le_refl I))
          (u.obs I I (le_refl I)) j (fun _ => rfl) hjm o)
        exact cm_pointMap_ext R (0 : E A.lab I) (NormalProduct.coordinates A.lab (le_refl I) 0)
          (dimE A.lab I) ⟨NormalProduct.coordinates A.lab (le_refl I),
            (NormalProduct.coordinates A.lab (le_refl I)).continuous⟩ j hc
          (fun w hw h' => hw ((NormalProduct.coordinates A.lab (le_refl I)).injective h')) hjm o
      show (chartDecomposition A R u.toNormalProductLaws I I (le_refl I) y y p c).symm
          (TensorProduct.map f LinearMap.id
            (obsDecomposition A R u.toNormalProductLaws I I (le_refl I) o)) = f o
      rw [hO, TensorProduct.map_tmul, LinearMap.id_apply, hC]
    by_cases hy : y.val ∈ A.charts.bd I
    · obtain ⟨ε, hObs, hChart⟩ := cm_exists_unit R u.leibniz (U₁ := E A.lab I)
        (U₂ := BoundaryRegular A I) (0 : E A.lab (I \ I)) (dimE A.lab (I \ I)) hk
      refine finish ε hObs (fun b => ?_)
      obtain ⟨he, heq⟩ := cm_edge_at c hy hy
      have hedge : ∀ w ∈ (c.edgeAt hy).source, (c.edgeAt hy) w = (w, 0) := by
        intro w hw
        obtain ⟨s, h1, h2⟩ := cm_edge_apply c hy w hw
        rw [cm_model_self c w.val s] at h1 h2
        exact Prod.ext (Subtype.ext h1) h2
      rw [chartDecomposition_symm_boundary A R u.toNormalProductLaws I I (le_refl I) y y p c hy hy
        he heq (regDim_split_boundary A I I (le_refl I) y hy) b ε]
      rw [cm_transport_unit R u.excision u.leibniz (c.edgeAt hy) ⟨y, hy⟩ he hedge heq
        (regDim A I - 1) (dimE A.lab (I \ I)) (regDim_split_boundary A I I (le_refl I) y hy)
        (u.boundary I I (le_refl I) y y p c hy) ε (hChart ⟨y, hy⟩)]
      exact eqToHom_cancel _ b
    · obtain ⟨ε, hObs, hChart⟩ := cm_exists_unit R u.leibniz (U₁ := E A.lab I)
        (U₂ := A.Regular I) (0 : E A.lab (I \ I)) (dimE A.lab (I \ I)) hk
      refine finish ε hObs (fun b => ?_)
      rw [chartDecomposition_symm_interior A R u.toNormalProductLaws I I (le_refl I) y y p c hy hy
        (regDim_split A I I (le_refl I) y) b ε]
      rw [cm_transport_unit R u.excision u.leibniz c.chart y c.atSource (cm_model_self c) c.atPoint
        (regDim A I) (dimE A.lab (I \ I)) (regDim_split A I I (le_refl I) y)
        (u.interior I I (le_refl I) y y p c hy) ε (hChart y)]
      exact eqToHom_cancel _ b
  refine LinearEquiv.ext fun g => ?_
  show (LinearEquiv.ofBijective _ (u.extension_bijective I I (le_refl I) y y p c)).symm g = g
  rw [LinearEquiv.symm_apply_eq]
  exact (key g).symm

end Laws

end ImplicitAtlas.Full.GA.Impl.ComparisonModel

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-- Independence of the local model, equivariance and the identity law for the normal
comparison of Pardon Def 4.1.3. -/
theorem comparisonModelFacts (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type)
    [CommRing R] :
    ImplicitAtlas.Full.GA.NormalComparisonIndependent A R ∧
      ImplicitAtlas.Full.GA.NormalComparisonEquivariant A R ∧
      ImplicitAtlas.Full.GA.NormalComparisonId A R :=
  ⟨ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent A R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant A R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity A R⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
