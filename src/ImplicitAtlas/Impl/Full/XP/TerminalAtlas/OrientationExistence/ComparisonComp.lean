import ImplicitAtlas.Specs.Full.GA.NormalComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic
import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# The comparison of Pardon Def 4.1.3 composes (Remark 4.2.2)

For `I ⊆ J ⊆ K` the composite of the two local product charts `K → J × E_{K∖J}` and
`J → I × E_{J∖I}` is, after regrouping `E_{J∖I} × E_{K∖J} ≅ E_{K∖I}`, a product chart for `I ⊆ K`.

* `cc_transport_comp` computes chart transport along the composite chart, using naturality and
  associativity of the point cross product.
* `cc_transport_compare` compares two product charts with the same zero slice whose normal
  coordinates can be joined by a straight line without creating new zeros.
* The obstruction side and the chart side of the normal extension are both instances of these.
-/

noncomputable section
open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.Impl.LocalCross ImplicitAtlas.Full.HA.Impl.PointHomotopy
open ImplicitAtlas.Full.HA.Impl.PointCrossAssoc (pointCross_assoc)
open ImplicitAtlas.Full.GA.Impl.BoundaryExact ImplicitAtlas.Full.GA.Impl.ComparisonModel

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ComparisonComp

section Abstract
variable (R : Type) [CommRing R]

theorem cc_pointMap_ext {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (n : ℕ) (f g : C(X,Y)) (h : ∀ v, f v = g v)
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (a : pointH R x n) :
    pointMap R x y n f hf a = pointMap R x y n g hg a := by
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

theorem cc_pointMap_id {X : Type} [TopologicalSpace X] (x : X) (n : ℕ) (f : C(X,X))
    (h : ∀ v, f v = v) (hf : Set.MapsTo f {x}ᶜ {x}ᶜ) (a : pointH R x n) :
    pointMap R x x n f hf a = a := by
  obtain rfl : f = ContinuousMap.id X := ContinuousMap.ext h
  unfold pointMap
  rw [show pairMap R ({x}ᶜ : Set X) {x}ᶜ (ContinuousMap.id X) hf = 𝟙 _ from pairMap_id R _ hf]
  rw [HomologicalComplex.homologyMap_id]
  rfl

theorem cc_relCast_eq {X : Type} [TopologicalSpace X] (x : X) {k k' : ℕ} (h : k = k')
    (h' : pointH R x k = pointH R x k') (v : pointH R x k) :
    relCast R h' v = castPt R x h v := by
  subst h
  rfl

/-- Identification of the inverse point cross products at two equal base points. -/
theorem cc_map_inverseCross_id (l : RelativeShuffleLeibniz R) {U V : Type}
    [TopologicalSpace U] [TopologicalSpace V] (p p' : U × V) (x : U) (v : V) (hp : p = (x, v))
    (hp' : p' = (x, v)) (N m n : ℕ) (hN : N = m + n)
    (hb : Function.Bijective (pointCross R l x v m n))
    (h : Set.MapsTo (ContinuousMap.id (U × V)) {p}ᶜ {p'}ᶜ) (t : pointH R x m ⊗[R] pointH R v n) :
    pointMap R p p' N (ContinuousMap.id _) h
        ((NormalProduct.inverseCross R l p x v hp N m n hN hb).symm t) =
      (NormalProduct.inverseCross R l p' x v hp' N m n hN hb).symm t := by
  subst hp hp'
  exact cc_pointMap_id R _ _ _ (fun _ => rfl) h _

/-- Naturality of the inverse point cross product, with the total degree transported. -/
theorem cc_inverseCross_map (l : RelativeShuffleLeibniz R) {U V U' V' : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U'] [TopologicalSpace V']
    (f : C(U, U')) (g : C(V, V')) (x : U) (v : V) (x' : U') (v' : V') (p' : U' × V')
    (hp : p' = (x', v')) (hf : Set.MapsTo f {x}ᶜ {x'}ᶜ) (hg : Set.MapsTo g {v}ᶜ {v'}ᶜ)
    (hm : Set.MapsTo (f.prodMap g) {(x, v)}ᶜ {p'}ᶜ) (N m n : ℕ) (hN : N = m + n)
    (hb : Function.Bijective (pointCross R l x' v' m n)) (a : pointH R x m) (b : pointH R v n) :
    pointMap R (x, v) p' N (f.prodMap g) hm
        (castPt R (x, v) hN.symm (pointCross R l x v m n (a ⊗ₜ[R] b))) =
      (NormalProduct.inverseCross R l p' x' v' hp N m n hN hb).symm
        (pointMap R x x' m f hf a ⊗ₜ[R] pointMap R v v' n g hg b) := by
  subst hp hN
  exact pointCross_natural R l x v x' v' f g hf hg hm m n a b

/-- Two product charts with the same zero slice, whose normal coordinates are joined by a segment
creating no new zeros, induce the same transport at a point of the slice. -/
theorem cc_transport_compare {X B F : Type} [TopologicalSpace X] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space X] [T2Space B] (exc : PointExcision R)
    (e e' : PartialHomeomorph X (B × F)) (z : X) (hz : z ∈ e.source) (hz' : z ∈ e'.source)
    (y : B) (hez : e z = (y, 0)) (hez' : e' z = (y, 0))
    (hnorm : ∀ w ∈ e.source, w ∈ e'.source → ∀ t : unitInterval,
      (1 - (t : ℝ)) • (e' w).2 + (t : ℝ) • (e w).2 = 0 → (e w).2 = 0)
    (hslice : ∀ w ∈ e.source, w ∈ e'.source → (e w).2 = 0 → (e' w).1 = (e w).1)
    (n : ℕ) (hp : Set.MapsTo (ContinuousMap.id (B × F)) {e z}ᶜ {e' z}ᶜ) (α : pointH R z n) :
    pointTransport R exc e' z hz' n α =
      pointMap R (e z) (e' z) n (ContinuousMap.id _) hp (pointTransport R exc e z hz n α) := by
  have hSo : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target e'.open_source
  have hyS : ((y, 0) : B × F) ∈ e.target ∩ e.symm ⁻¹' e'.source := by
    rw [← hez]
    refine ⟨e.map_source hz, ?_⟩
    show e.symm (e z) ∈ e'.source
    rw [e.left_inv hz]
    exact hz'
  obtain ⟨U, V, hU, hV, hyU, h0V, hUV⟩ := isOpen_prod_iff.mp hSo y 0 hyS
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 h0V
  let T : Set (B × F) := U ×ˢ Metric.ball 0 ε
  have hTS : T ⊆ e.target ∩ e.symm ⁻¹' e'.source := fun q hq => hUV ⟨hq.1, hεV hq.2⟩
  let O : Set X := e.source ∩ e ⁻¹' T
  have hO : IsOpen O :=
    e.continuousOn.isOpen_inter_preimage e.open_source (hU.prod Metric.isOpen_ball)
  have hzO : z ∈ O := ⟨hz, by
    show e z ∈ T
    rw [hez]
    exact ⟨hyU, Metric.mem_ball_self hε⟩⟩
  have hOs : O ⊆ e.source := Set.inter_subset_left
  have hOs' : O ⊆ e'.source := fun w hw => by
    have h : e.symm (e w) ∈ e'.source := (hTS hw.2).2
    rwa [e.left_inv hw.1] at h
  obtain ⟨a0, rfl⟩ := (exc X O hO z hzO n).2 α
  let g1 : C(O, B × F) := ⟨fun v => e' v.val,
    e'.continuousOn.comp_continuous continuous_subtype_val (fun v => hOs' v.2)⟩
  let g0 : C(O, B × F) := ⟨fun v => e v.val,
    e.continuousOn.comp_continuous continuous_subtype_val (fun v => hOs v.2)⟩
  have hg1 : Set.MapsTo g1 {(⟨z, hzO⟩ : O)}ᶜ {e' z}ᶜ := fun v hv hc =>
    hv (Subtype.ext (e'.injOn (hOs' v.2) hz' hc))
  have hg0 : Set.MapsTo g0 {(⟨z, hzO⟩ : O)}ᶜ {e z}ᶜ := fun v hv hc =>
    hv (Subtype.ext (e.injOn (hOs v.2) hz hc))
  rw [cm_pointTransport_incl R exc e' z hz' n O hOs' hzO a0 g1 (fun _ => rfl) hg1,
    cm_pointTransport_incl R exc e z hz n O hOs hzO a0 g0 (fun _ => rfl) hg0,
    ← pointMap_comp R (⟨z, hzO⟩ : O) (e z) (e' z) n g0 (ContinuousMap.id _) hg0 hp]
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
  have hg1c : Continuous (fun q : O × unitInterval => g1 q.1) := g1.continuous.comp continuous_fst
  have hsc : Continuous (fun q : O × unitInterval => (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  let m : C(O × unitInterval, B × F) :=
    ⟨fun q => ((g0 q.1).1, (1 - (q.2 : ℝ)) • (g0 q.1).2),
      (continuous_fst.comp hg0c).prod_mk
        ((continuous_const.sub hsc).smul (continuous_snd.comp hg0c))⟩
  have hmT : ∀ q, m q ∈ T := fun q => hmem q.1 q.2
  have c1 : Continuous (fun q => e.symm (m q)) :=
    e.continuousOn_symm.comp_continuous m.continuous (fun q => (hTS (hmT q)).1)
  have c2 : Continuous (fun q => e' (e.symm (m q))) :=
    e'.continuousOn.comp_continuous c1 (fun q => (hTS (hmT q)).2)
  let H : C(O × unitInterval, B × F) :=
    ⟨fun q => ((e' (e.symm (m q))).1,
        (1 - (q.2 : ℝ)) • (g1 q.1).2 + (q.2 : ℝ) • (g0 q.1).2),
      (continuous_fst.comp c2).prod_mk
        (((continuous_const.sub hsc).smul (continuous_snd.comp hg1c)).add
          (hsc.smul (continuous_snd.comp hg0c)))⟩
  have h0 : ∀ v : O, g1 v = H (v, 0) := by
    intro v
    have hm0 : m (v, 0) = e v.val := by
      show ((e v.val).1, (1 - ((0 : unitInterval) : ℝ)) • (e v.val).2) = e v.val
      simp
    show e' v.val = ((e' (e.symm (m (v, 0)))).1,
      (1 - ((0 : unitInterval) : ℝ)) • (e' v.val).2 + ((0 : unitInterval) : ℝ) • (e v.val).2)
    rw [hm0, e.left_inv (hOs v.2)]
    refine Prod.ext rfl ?_
    simp
  have h1 : ∀ v : O, ((ContinuousMap.id (B × F)).comp g0) v = H (v, 1) := by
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
    show e v.val = ((e' (e.symm (m (v, 1)))).1,
      (1 - ((1 : unitInterval) : ℝ)) • (e' v.val).2 + ((1 : unitInterval) : ℝ) • (e v.val).2)
    rw [hm1, hs]
    refine Prod.ext rfl ?_
    simp
  have hpunct : ∀ (v : O) (t : unitInterval), v ≠ ⟨z, hzO⟩ → H (v, t) ≠ e' z := by
    intro v t hv hc
    apply hv
    apply Subtype.ext
    rw [hez'] at hc
    have hc1 : (e' (e.symm (m (v, t)))).1 = y := congrArg Prod.fst hc
    have hc2 : (1 - (t : ℝ)) • (e' v.val).2 + (t : ℝ) • (e v.val).2 = 0 := congrArg Prod.snd hc
    have h2 : (e v.val).2 = 0 := hnorm v.val (hOs v.2) (hOs' v.2) t hc2
    have hm2 : m (v, t) = e v.val := by
      show ((e v.val).1, (1 - (t : ℝ)) • (e v.val).2) = e v.val
      rw [h2, smul_zero]
      exact Prod.ext rfl h2.symm
    rw [hm2, e.left_inv (hOs v.2)] at hc1
    rw [hslice v.val (hOs v.2) (hOs' v.2) h2] at hc1
    have h3 : e v.val = e z := by
      rw [hez]
      exact Prod.ext hc1 h2
    exact e.injOn (hOs v.2) hz h3
  exact LinearMap.congr_fun (pointMap_eq_of_homotopy R (⟨z, hzO⟩ : O) (e' z) n H g1
    ((ContinuousMap.id (B × F)).comp g0) h0 h1 hpunct hg1 (hp.comp hg0)) a0

/-- The same comparison, on the inverse of the product decomposition. -/
theorem cc_decomposition_compare {X B F : Type} [TopologicalSpace X] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space X] [T2Space B] (exc : PointExcision R)
    (l : RelativeShuffleLeibniz R)
    (e e' : PartialHomeomorph X (B × F)) (z : X) (hz : z ∈ e.source) (hz' : z ∈ e'.source)
    (y : B) (hez : e z = (y, 0)) (hez' : e' z = (y, 0))
    (hnorm : ∀ w ∈ e.source, w ∈ e'.source → ∀ t : unitInterval,
      (1 - (t : ℝ)) • (e' w).2 + (t : ℝ) • (e w).2 = 0 → (e w).2 = 0)
    (hslice : ∀ w ∈ e.source, w ∈ e'.source → (e w).2 = 0 → (e' w).1 = (e w).1)
    (n m k : ℕ) (hN : n = m + k) (hb : Function.Bijective (pointCross R l y (0 : F) m k))
    (t : pointH R y m ⊗[R] pointH R (0 : F) k) :
    (pointTransport R exc e z hz n).symm
        ((NormalProduct.inverseCross R l (e z) y 0 hez n m k hN hb).symm t) =
      (pointTransport R exc e' z hz' n).symm
        ((NormalProduct.inverseCross R l (e' z) y 0 hez' n m k hN hb).symm t) := by
  have hp : Set.MapsTo (ContinuousMap.id (B × F)) {e z}ᶜ {e' z}ᶜ := by
    intro q hq hc
    exact hq (show q = e z from (show q = e' z from hc).trans (hez'.trans hez.symm))
  rw [LinearEquiv.eq_symm_apply,
    cc_transport_compare R exc e e' z hz hz' y hez hez' hnorm hslice n hp,
    LinearEquiv.apply_symm_apply]
  exact cc_map_inverseCross_id R l (e z) (e' z) y 0 hez hez' n m k hN hb hp t

/-- The composite of two product charts, with the normal factors regrouped. -/
def cc_compChart {W V B F G H : Type} [TopologicalSpace W] [TopologicalSpace V]
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    (e1 : PartialHomeomorph W (V × G)) (e0 : PartialHomeomorph V (B × F)) (χ : H ≃ₜ F × G) :
    PartialHomeomorph W (B × H) :=
  e1.trans ((e0.prod (PartialHomeomorph.refl G)).trans
    ((Homeomorph.prodAssoc B F G).trans
      ((Homeomorph.refl B).prodCongr χ.symm)).toPartialHomeomorph)

theorem cc_compChart_apply {W V B F G H : Type} [TopologicalSpace W] [TopologicalSpace V]
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    (e1 : PartialHomeomorph W (V × G)) (e0 : PartialHomeomorph V (B × F)) (χ : H ≃ₜ F × G) (w : W) :
    cc_compChart e1 e0 χ w =
      ((e0 (e1 w).1).1, χ.symm ((e0 (e1 w).1).2, (e1 w).2)) := rfl

theorem cc_compChart_source {W V B F G H : Type} [TopologicalSpace W] [TopologicalSpace V]
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    (e1 : PartialHomeomorph W (V × G)) (e0 : PartialHomeomorph V (B × F)) (χ : H ≃ₜ F × G) (w : W) :
    w ∈ (cc_compChart e1 e0 χ).source ↔ w ∈ e1.source ∧ (e1 w).1 ∈ e0.source := by
  simp [cc_compChart]

theorem cc_compChart_point {W V B F G H : Type} [TopologicalSpace W] [TopologicalSpace V]
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    [Zero F] [Zero G] [Zero H]
    (e1 : PartialHomeomorph W (V × G)) (e0 : PartialHomeomorph V (B × F)) (χ : H ≃ₜ F × G)
    (hχ : χ 0 = (0, 0)) (w : W) (v : V) (y : B) (h1 : e1 w = (v, 0)) (h0 : e0 v = (y, 0)) :
    cc_compChart e1 e0 χ w = (y, 0) := by
  rw [cc_compChart_apply, h1]
  show ((e0 v).1, χ.symm ((e0 v).2, (0 : G))) = (y, 0)
  rw [h0]
  show (y, χ.symm ((0 : F), (0 : G))) = (y, 0)
  rw [← hχ, χ.symm_apply_apply]

/-- Transport along two successive product charts equals transport along their composite. -/
theorem cc_transport_comp {W V B F G H : Type} [TopologicalSpace W] [TopologicalSpace V]
    [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    [Zero F] [Zero G] [Zero H] [T2Space W] [T2Space V] [T2Space B] [T2Space F] [T2Space G]
    [T2Space H] (exc : PointExcision R) (l : RelativeShuffleLeibniz R)
    (e1 : PartialHomeomorph W (V × G)) (e0 : PartialHomeomorph V (B × F)) (χ : H ≃ₜ F × G)
    (hχ : χ 0 = (0, 0)) (w : W) (hw : w ∈ e1.source) (v : V) (hv : v ∈ e0.source) (y : B)
    (h1 : e1 w = (v, 0)) (h0 : e0 v = (y, 0))
    (hw2 : w ∈ (cc_compChart e1 e0 χ).source) (h2 : cc_compChart e1 e0 χ w = (y, 0))
    (p q r s n01 N : ℕ) (hs : s = q + r) (h01 : n01 = p + q) (hN1 : N = n01 + r) (hN2 : N = p + s)
    (hb0 : Function.Bijective (pointCross R l y (0 : F) p q))
    (hb1 : Function.Bijective (pointCross R l v (0 : G) n01 r))
    (hb2 : Function.Bijective (pointCross R l y (0 : H) p s))
    (hb3 : Function.Bijective (pointCross R l (0 : F) (0 : G) q r))
    (a : pointH R y p) (b : pointH R (0 : F) q) (c : pointH R (0 : G) r) :
    (pointTransport R exc e1 w hw N).symm
        ((NormalProduct.inverseCross R l (e1 w) v 0 h1 N n01 r hN1 hb1).symm
          ((pointTransport R exc e0 v hv n01).symm
              ((NormalProduct.inverseCross R l (e0 v) y 0 h0 n01 p q h01 hb0).symm (a ⊗ₜ[R] b))
            ⊗ₜ[R] c)) =
      (pointTransport R exc (cc_compChart e1 e0 χ) w hw2 N).symm
        ((NormalProduct.inverseCross R l (cc_compChart e1 e0 χ w) y 0 h2 N p s hN2 hb2).symm
          (a ⊗ₜ[R] ((pointHomeomorph R χ 0 s).trans
            (NormalProduct.inverseCross R l (χ 0) (0 : F) (0 : G) hχ s q r hs hb3)).symm
              (b ⊗ₜ[R] c))) := by
  subst hs h01 hN1
  obtain ⟨β0, hβ0⟩ := (exc V e0.source e0.open_source v hv (p + q)).2
    ((pointTransport R exc e0 v hv (p + q)).symm
      ((NormalProduct.inverseCross R l (e0 v) y 0 h0 (p + q) p q rfl hb0).symm (a ⊗ₜ[R] b)))
  rw [← hβ0]
  obtain ⟨α0, hα0⟩ := (exc W _ (cc_compChart e1 e0 χ).open_source w hw2 (p + q + r)).2
    ((pointTransport R exc e1 w hw (p + q + r)).symm
      ((NormalProduct.inverseCross R l (e1 w) v 0 h1 (p + q + r) (p + q) r rfl hb1).symm
        (pointInclusion R e0.source v hv (p + q) β0 ⊗ₜ[R] c)))
  rw [← hα0, LinearEquiv.eq_symm_apply]
  have hT1 : pointTransport R exc e1 w hw (p + q + r)
      (pointInclusion R (cc_compChart e1 e0 χ).source w hw2 (p + q + r) α0) =
      (NormalProduct.inverseCross R l (e1 w) v 0 h1 (p + q + r) (p + q) r rfl hb1).symm
        (pointInclusion R e0.source v hv (p + q) β0 ⊗ₜ[R] c) := by
    rw [hα0, LinearEquiv.apply_symm_apply]
  have hS : ∀ u : (cc_compChart e1 e0 χ).source, u.val ∈ e1.source ∧ (e1 u.val).1 ∈ e0.source :=
    fun u => (cc_compChart_source e1 e0 χ u.val).1 u.2
  let g1 : C((cc_compChart e1 e0 χ).source, V × G) := ⟨fun u => e1 u.val,
    e1.continuousOn.comp_continuous continuous_subtype_val (fun u => (hS u).1)⟩
  let κ1 : C((cc_compChart e1 e0 χ).source, e0.source × G) :=
    ⟨fun u => (⟨(e1 u.val).1, (hS u).2⟩, (e1 u.val).2),
      ((continuous_fst.comp g1.continuous).subtype_mk (fun u => (hS u).2)).prod_mk
        (continuous_snd.comp g1.continuous)⟩
  let i0 : C(e0.source, V) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιm : C(e0.source × G, V × G) := i0.prodMap (ContinuousMap.id G)
  have hι : Topology.IsOpenEmbedding ιm :=
    (e0.open_source.isOpenEmbedding_subtypeVal).prodMap Topology.IsOpenEmbedding.id
  have hg1 : Set.MapsTo g1 {(⟨w, hw2⟩ : (cc_compChart e1 e0 χ).source)}ᶜ {e1 w}ᶜ :=
    fun u hu hc => hu (Subtype.ext (e1.injOn (hS u).1 hw hc))
  have hκ1 : Set.MapsTo κ1 {(⟨w, hw2⟩ : (cc_compChart e1 e0 χ).source)}ᶜ
      {((⟨v, hv⟩ : e0.source), (0 : G))}ᶜ := by
    intro u hu hc
    apply hu
    apply Subtype.ext
    have hc' : κ1 u = ((⟨v, hv⟩ : e0.source), (0 : G)) := hc
    have c1 : (e1 u.val).1 = v := congrArg (fun q => q.1.val) hc'
    have c2 : (e1 u.val).2 = 0 := congrArg Prod.snd hc'
    exact e1.injOn (hS u).1 hw ((Prod.ext c1 c2 : e1 u.val = (v, 0)).trans h1.symm)
  have hιm : Set.MapsTo ιm {((⟨v, hv⟩ : e0.source), (0 : G))}ᶜ {e1 w}ᶜ :=
    mapsTo_punctured ιm hι.injective _ _ h1.symm
  have hgT : pointTransport R exc e1 w hw (p + q + r)
      (pointInclusion R (cc_compChart e1 e0 χ).source w hw2 (p + q + r) α0) =
      pointMap R (⟨w, hw2⟩ : (cc_compChart e1 e0 χ).source) (e1 w) (p + q + r) g1 hg1 α0 :=
    cm_pointTransport_incl R exc e1 w hw (p + q + r) (cc_compChart e1 e0 χ).source
      (fun u hu => ((cc_compChart_source e1 e0 χ u).1 hu).1) hw2 α0 g1 (fun _ => rfl) hg1
  have hi0 : Set.MapsTo i0 {(⟨v, hv⟩ : e0.source)}ᶜ {v}ᶜ := fun u hu hc => hu (Subtype.ext hc)
  have hid : Set.MapsTo (ContinuousMap.id G) {(0 : G)}ᶜ {(0 : G)}ᶜ := fun _ h => h
  have hcross : (NormalProduct.inverseCross R l (e1 w) v 0 h1 (p + q + r) (p + q) r rfl hb1).symm
        (pointInclusion R e0.source v hv (p + q) β0 ⊗ₜ[R] c) =
      pointMap R ((⟨v, hv⟩ : e0.source), (0 : G)) (e1 w) (p + q + r) ιm hιm
        (pointCross R l (⟨v, hv⟩ : e0.source) (0 : G) (p + q) r (β0 ⊗ₜ[R] c)) := by
    have h := cc_inverseCross_map R l i0 (ContinuousMap.id G) (⟨v, hv⟩ : e0.source) (0 : G) v 0
      (e1 w) h1 hi0 hid hιm (p + q + r) (p + q) r rfl hb1 β0 c
    rw [cc_pointMap_id R (0 : G) r (ContinuousMap.id G) (fun _ => rfl) hid c] at h
    exact h.symm
  have hκ : pointMap R (⟨w, hw2⟩ : (cc_compChart e1 e0 χ).source)
        ((⟨v, hv⟩ : e0.source), (0 : G)) (p + q + r) κ1 hκ1 α0 =
      pointCross R l (⟨v, hv⟩ : e0.source) (0 : G) (p + q) r (β0 ⊗ₜ[R] c) := by
    apply (pointMap_bijective R ιm hι _ _ h1.symm (p + q + r) hιm).1
    rw [← pointMap_comp R _ _ (e1 w) (p + q + r) κ1 ιm hκ1 hιm, ← hcross, ← hT1, hgT]
    exact cc_pointMap_ext R _ _ _ _ _ (fun _ => rfl) _ _ _
  let k0 : C(e0.source, B × F) := ⟨fun u => e0 u.val,
    e0.continuousOn.comp_continuous continuous_subtype_val (fun u => u.2)⟩
  have hk0' : Set.MapsTo k0 {(⟨v, hv⟩ : e0.source)}ᶜ {e0 v}ᶜ :=
    fun u hu hc => hu (Subtype.ext (e0.injOn u.2 hv hc))
  have hk0 : Set.MapsTo k0 {(⟨v, hv⟩ : e0.source)}ᶜ {(y, (0 : F))}ᶜ :=
    fun u hu hc => hk0' hu (show k0 u = e0 v from (show k0 u = (y, 0) from hc).trans h0.symm)
  have hidp : Set.MapsTo (ContinuousMap.id (B × F)) {e0 v}ᶜ {(y, (0 : F))}ᶜ :=
    fun q hq hc => hq (show q = e0 v from (show q = (y, 0) from hc).trans h0.symm)
  have hβ : pointMap R (⟨v, hv⟩ : e0.source) (y, (0 : F)) (p + q) k0 hk0 β0 =
      pointCross R l y (0 : F) p q (a ⊗ₜ[R] b) := by
    have hT0 : pointMap R (⟨v, hv⟩ : e0.source) (e0 v) (p + q) k0 hk0' β0 =
        (NormalProduct.inverseCross R l (e0 v) y 0 h0 (p + q) p q rfl hb0).symm (a ⊗ₜ[R] b) := by
      rw [← cm_pointTransport_incl R exc e0 v hv (p + q) e0.source subset_rfl hv β0 k0
        (fun _ => rfl) hk0', hβ0, LinearEquiv.apply_symm_apply]
    have e3 : pointMap R (⟨v, hv⟩ : e0.source) (y, (0 : F)) (p + q) k0 hk0 β0 =
        pointMap R (e0 v) (y, (0 : F)) (p + q) (ContinuousMap.id _) hidp
          (pointMap R (⟨v, hv⟩ : e0.source) (e0 v) (p + q) k0 hk0' β0) := by
      rw [← pointMap_comp R _ _ _ (p + q) k0 (ContinuousMap.id _) hk0' hidp]
      exact cc_pointMap_ext R _ _ _ _ _ (fun _ => rfl) _ _ _
    rw [e3, hT0, cc_map_inverseCross_id R l (e0 v) (y, (0 : F)) y 0 h0 rfl (p + q) p q rfl hb0]
    rfl
  let k1 : C(e0.source × G, (B × F) × G) := k0.prodMap (ContinuousMap.id G)
  have hk1 : Set.MapsTo k1 {((⟨v, hv⟩ : e0.source), (0 : G))}ᶜ {((y, (0 : F)), (0 : G))}ᶜ := by
    intro q hq hc
    apply hq
    have hc' : k1 q = ((y, (0 : F)), (0 : G)) := hc
    have c1 : k0 q.1 = (y, 0) := congrArg Prod.fst hc'
    have c2 : q.2 = 0 := congrArg Prod.snd hc'
    exact Prod.ext (Subtype.ext (e0.injOn q.1.2 hv (c1.trans h0.symm))) c2
  have h5 : pointMap R ((⟨v, hv⟩ : e0.source), (0 : G)) ((y, (0 : F)), (0 : G)) (p + q + r) k1 hk1
        (pointCross R l (⟨v, hv⟩ : e0.source) (0 : G) (p + q) r (β0 ⊗ₜ[R] c)) =
      pointCross R l (y, (0 : F)) (0 : G) (p + q) r
        (pointCross R l y (0 : F) p q (a ⊗ₜ[R] b) ⊗ₜ[R] c) := by
    refine (pointCross_natural R l (⟨v, hv⟩ : e0.source) (0 : G) (y, (0 : F)) (0 : G) k0
      (ContinuousMap.id G) hk0 hid hk1 (p + q) r β0 c).trans ?_
    rw [hβ, cc_pointMap_id R (0 : G) r (ContinuousMap.id G) (fun _ => rfl) hid c]
  let α : C((B × F) × G, B × (F × G)) :=
    ⟨fun z => (z.1.1, (z.1.2, z.2)), (continuous_fst.comp continuous_fst).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)⟩
  have hα : Set.MapsTo α {((y, (0 : F)), (0 : G))}ᶜ {(y, ((0 : F), (0 : G)))}ᶜ := by
    intro z hz hc
    apply hz
    have hc' : α z = (y, ((0 : F), (0 : G))) := hc
    have c1 : z.1.1 = y := congrArg Prod.fst hc'
    have c2 : z.1.2 = 0 := congrArg (fun t => t.2.1) hc'
    have c3 : z.2 = 0 := congrArg (fun t => t.2.2) hc'
    exact Prod.ext (Prod.ext c1 c2) c3
  have h6 := pointCross_assoc R l y (0 : F) (0 : G) p q r a b c α (fun _ => rfl) hα
  rw [cc_relCast_eq R _ (Nat.add_assoc p q r).symm] at h6
  let χs : C(F × G, H) := ⟨χ.symm, χ.symm.continuous⟩
  have hχs : Set.MapsTo χs {((0 : F), (0 : G))}ᶜ {(0 : H)}ᶜ := by
    intro z hz hc
    apply hz
    have h := congrArg χ (show χ.symm z = 0 from hc)
    rw [χ.apply_symm_apply, hχ] at h
    exact h
  have hidB : Set.MapsTo (ContinuousMap.id B) {y}ᶜ {y}ᶜ := fun _ h => h
  let k2 : C(B × (F × G), B × H) := (ContinuousMap.id B).prodMap χs
  have hk2 : Set.MapsTo k2 {(y, ((0 : F), (0 : G)))}ᶜ {cc_compChart e1 e0 χ w}ᶜ := by
    intro z hz hc
    apply hz
    have hc' : k2 z = (y, (0 : H)) := (show k2 z = cc_compChart e1 e0 χ w from hc).trans h2
    have c1 : z.1 = y := congrArg Prod.fst hc'
    have c2 : χ.symm z.2 = 0 := congrArg Prod.snd hc'
    have c3 := congrArg χ c2
    rw [χ.apply_symm_apply, hχ] at c3
    exact Prod.ext c1 c3
  have h7 : pointMap R ((0 : F), (0 : G)) (0 : H) (q + r) χs hχs
        (pointCross R l (0 : F) (0 : G) q r (b ⊗ₜ[R] c)) =
      ((pointHomeomorph R χ 0 (q + r)).trans
        (NormalProduct.inverseCross R l (χ 0) (0 : F) (0 : G) hχ (q + r) q r rfl hb3)).symm
          (b ⊗ₜ[R] c) := by
    rw [LinearEquiv.eq_symm_apply, LinearEquiv.trans_apply, ← LinearEquiv.eq_symm_apply]
    let χm : C(H, F × G) := ⟨χ, χ.continuous⟩
    have hχm : Set.MapsTo χm {(0 : H)}ᶜ {χ 0}ᶜ := fun z hz hc => hz (χ.injective hc)
    have hidFG : Set.MapsTo (ContinuousMap.id (F × G)) {((0 : F), (0 : G))}ᶜ {χ 0}ᶜ :=
      fun z hz hc => hz (show z = ((0 : F), (0 : G)) from (show z = χ 0 from hc).trans hχ)
    show pointMap R (0 : H) (χ 0) (q + r) χm hχm
        (pointMap R ((0 : F), (0 : G)) (0 : H) (q + r) χs hχs
          (pointCross R l (0 : F) (0 : G) q r (b ⊗ₜ[R] c))) = _
    rw [← pointMap_comp R _ _ _ (q + r) χs χm hχs hχm]
    refine (cc_pointMap_ext R _ _ _ (χm.comp χs) (ContinuousMap.id _)
      (fun z => χ.apply_symm_apply z) (hχm.comp hχs) hidFG _).trans ?_
    exact cc_map_inverseCross_id R l ((0 : F), (0 : G)) (χ 0) 0 0 rfl hχ (q + r) q r rfl hb3 hidFG
      (b ⊗ₜ[R] c)
  have h8 := cc_inverseCross_map R l (ContinuousMap.id B) χs y ((0 : F), (0 : G)) y (0 : H)
    (cc_compChart e1 e0 χ w) h2 hidB hχs hk2 (p + q + r) p (q + r) hN2 hb2 a
    (pointCross R l (0 : F) (0 : G) q r (b ⊗ₜ[R] c))
  rw [cc_pointMap_id R y p (ContinuousMap.id B) (fun _ => rfl) hidB a, h7] at h8
  refine Eq.trans ?_ h8
  rw [← h6, ← h5, ← hκ]
  let g2 : C((cc_compChart e1 e0 χ).source, B × H) := ⟨fun u => cc_compChart e1 e0 χ u.val,
    (cc_compChart e1 e0 χ).continuousOn.comp_continuous continuous_subtype_val (fun u => u.2)⟩
  have hg2 : Set.MapsTo g2 {(⟨w, hw2⟩ : (cc_compChart e1 e0 χ).source)}ᶜ
      {cc_compChart e1 e0 χ w}ᶜ :=
    fun u hu hc => hu (Subtype.ext ((cc_compChart e1 e0 χ).injOn u.2 hw2 hc))
  rw [cm_pointTransport_incl R exc (cc_compChart e1 e0 χ) w hw2 (p + q + r)
      (cc_compChart e1 e0 χ).source subset_rfl hw2 α0 g2 (fun _ => rfl) hg2,
    ← pointMap_comp R _ _ _ (p + q + r) κ1 k1 hκ1 hk1,
    ← pointMap_comp R _ _ _ (p + q + r) (k1.comp κ1) α (hk1.comp hκ1) hα,
    ← pointMap_comp R _ _ _ (p + q + r) (α.comp (k1.comp κ1)) k2 (hα.comp (hk1.comp hκ1)) hk2]
  exact cc_pointMap_ext R _ _ _ _ _ (fun _ => rfl) _ _ _

theorem cc_transport_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] (exc : PointExcision R) (h : X ≃ₜ Y) (x : X)
    (hx : x ∈ h.toPartialHomeomorph.source) (n : ℕ) (a : pointH R x n) :
    pointTransport R exc h.toPartialHomeomorph x hx n a = pointHomeomorph R h x n a := by
  have hm : Set.MapsTo (⟨h, h.continuous⟩ : C(X, Y)) {x}ᶜ {h x}ᶜ :=
    fun _ hw he => hw (h.injective he)
  exact cm_pointTransport_of_eq R exc h.toPartialHomeomorph x hx n ⟨h, h.continuous⟩
    (fun _ _ => rfl) hm a

end Abstract

section Geometry
variable {ι : Type} [DecidableEq ι] (L : Labels.{0,0} ι) {I J K : Finset ι}

/-- `E_{K∖I} ≅ E_{J∖I} × E_{K∖J}`. -/
def cc_chi (hIJ : I ⊆ J) (hJK : J ⊆ K) : E L (K \ I) ≃ₜ (E L (J \ I) × E L (K \ J)) where
  toFun e :=
    (fun a => e ⟨a.val, Finset.mem_sdiff.mpr
        ⟨hJK (Finset.mem_sdiff.mp a.property).1, (Finset.mem_sdiff.mp a.property).2⟩⟩,
      fun a => e ⟨a.val, Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp a.property).1, fun h => (Finset.mem_sdiff.mp a.property).2 (hIJ h)⟩⟩)
  invFun v a := if ha : a.val ∈ J then
      v.1 ⟨a.val, Finset.mem_sdiff.mpr ⟨ha, (Finset.mem_sdiff.mp a.property).2⟩⟩
    else v.2 ⟨a.val, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp a.property).1, ha⟩⟩
  left_inv e := by
    funext a
    dsimp
    split <;> rfl
  right_inv v := by
    apply Prod.ext
    · funext a
      have ha := Finset.mem_sdiff.mp a.property
      change (if hb : a.val ∈ J then v.1 ⟨a.val, Finset.mem_sdiff.mpr ⟨hb, ha.2⟩⟩
        else v.2 ⟨a.val, Finset.mem_sdiff.mpr ⟨hJK ha.1, hb⟩⟩) = v.1 a
      rw [dif_pos ha.1]
    · funext a
      have ha := Finset.mem_sdiff.mp a.property
      change (if hb : a.val ∈ J then
          v.1 ⟨a.val, Finset.mem_sdiff.mpr ⟨hb, fun h => ha.2 (hIJ h)⟩⟩
        else v.2 ⟨a.val, Finset.mem_sdiff.mpr ⟨ha.1, hb⟩⟩) = v.2 a
      rw [dif_neg ha.2]
  continuous_toFun := by
    refine Continuous.prod_mk ?_ ?_
    · exact continuous_pi fun a => continuous_apply _
    · exact continuous_pi fun a => continuous_apply _
  continuous_invFun := by
    apply continuous_pi
    intro a
    by_cases ha : a.val ∈ J
    · simp only [dif_pos ha]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dif_neg ha]
      exact (continuous_apply _).comp continuous_snd

theorem cc_chi_zero (hIJ : I ⊆ J) (hJK : J ⊆ K) : cc_chi L hIJ hJK 0 = (0, 0) := rfl

theorem cc_dim (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    dimE L (K \ I) = dimE L (J \ I) + dimE L (K \ J) := by
  have h1 := NormalProduct.sum_dim L hJK
  have h2 := NormalProduct.sum_dim L hIJ
  have h3 := NormalProduct.sum_dim L (hIJ.trans hJK)
  omega

theorem cc_obs_bij (R : Type) [CommRing R] (l : RelativeShuffleLeibniz R) (S T U : Finset ι)
    (h : T = U)
    (hb : Function.Bijective (pointCross R l (0 : E L S) (0 : E L T) (dimE L S) (dimE L T))) :
    Function.Bijective (pointCross R l (0 : E L S) (0 : E L U) (dimE L S) (dimE L U)) := by
  subst h
  exact hb

end Geometry

section Laws
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : Atlas X ι d) (R : Type) [CommRing R]

/-- The two hypotheses of the comparison theorem, for the composite of two normal models. -/
theorem cc_models {I J K : Finset ι} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    {y : A.Regular I} {z : A.Regular J} {w : A.Regular K}
    (cKJ : NormalModel A J K z w) (cJI : NormalModel A I J y z) (cKI : NormalModel A I K y w)
    (u : A.Regular K) (h1 : u ∈ cKI.chart.source) (h2 : u ∈ cKJ.chart.source)
    (h3 : (cKJ.chart u).1 ∈ cJI.chart.source) :
    (∀ t : unitInterval,
      (1 - (t : ℝ)) • (cc_chi A.lab hIJ hJK).symm
          ((cJI.chart (cKJ.chart u).1).2, (cKJ.chart u).2) +
        (t : ℝ) • (cKI.chart u).2 = 0 → (cKI.chart u).2 = 0) ∧
    ((cKI.chart u).2 = 0 → (cJI.chart (cKJ.chart u).1).1 = (cKI.chart u).1) := by
  set χ := cc_chi A.lab hIJ hJK with hχdef
  set v := (cKJ.chart u).1 with hvdef
  have n2 : (cKJ.chart u).2 = added A.charts J K u.val := cKJ.normal u h2
  have n1 : (cJI.chart v).2 = added A.charts I J v.val := cJI.normal v h3
  have n : (cKI.chart u).2 = added A.charts I K u.val := cKI.normal u h1
  have hsnd : (χ (cKI.chart u).2).2 = (cKJ.chart u).2 := by
    rw [n, n2]
    rfl
  have hfoot : (cKJ.chart u).2 = 0 → Foot A.transitions J K u.val v.val := by
    intro h0
    have hz : u.val ∈ extraZero A.charts J K := fun a ha =>
      congrFun (n2.symm.trans h0) ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩
    exact cKJ.slice u h2 hz
  have hfst : (cKJ.chart u).2 = 0 → (cJI.chart v).2 = (χ (cKI.chart u).2).1 := by
    intro h0
    rw [n1, n]
    funext a
    exact A.compatible.2.2.1 J K hJK u.val v.val (hfoot h0)
      ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
  constructor
  · intro t ht
    have key : (cKJ.chart u).2 = 0 := by
      have h := congrArg (fun e => (χ e).2) ht
      have lin : (χ ((1 - (t : ℝ)) • χ.symm ((cJI.chart v).2, (cKJ.chart u).2) +
          (t : ℝ) • (cKI.chart u).2)).2 =
          (1 - (t : ℝ)) • (χ (χ.symm ((cJI.chart v).2, (cKJ.chart u).2))).2 +
            (t : ℝ) • (χ (cKI.chart u).2).2 := rfl
      have z0 : (χ 0).2 = 0 := rfl
      simp only at h
      rw [lin, z0, χ.apply_symm_apply, hsnd, ← add_smul, sub_add_cancel, one_smul] at h
      exact h
    have e1 : χ.symm ((cJI.chart v).2, (cKJ.chart u).2) = (cKI.chart u).2 := by
      rw [hfst key, ← hsnd]
      exact χ.symm_apply_apply _
    rw [e1, ← add_smul, sub_add_cancel, one_smul] at ht
    exact ht
  · intro h0
    have key : (cKJ.chart u).2 = 0 := by
      rw [← hsnd, h0]
      rfl
    have hfirst : (cJI.chart v).2 = 0 := by
      rw [hfst key, h0]
      rfl
    have hz1 : v.val ∈ extraZero A.charts I J := fun a ha =>
      congrFun (n1.symm.trans hfirst) ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩
    have hz2 : u.val ∈ extraZero A.charts I K := fun a ha =>
      congrFun (n.symm.trans h0) ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩
    have f1 := (A.compatible.2.1 I J K hIJ hJK u.val (cJI.chart v).1.val).2
      ⟨v.val, hfoot key, cJI.slice v h3 hz1⟩
    have f2 := cKI.slice u h1 hz2
    obtain ⟨_, _, q1⟩ := f1
    obtain ⟨_, _, q2⟩ := f2
    exact Subtype.ext (q1.symm.trans q2)

theorem cc_edge_apply {I J : Finset ι} {y : A.Regular I} {z : A.Regular J}
    (c : NormalModel A I J y z) (hz : z.val ∈ A.charts.bd J)
    (w : BoundaryRegular A J) (hw : w ∈ (c.edgeAt hz).source) :
    w.val ∈ c.chart.source ∧ ((c.edgeAt hz) w).1.val = (c.chart w.val).1 ∧
      ((c.edgeAt hz) w).2 = (c.chart w.val).2 := by
  have h := c.edgeAtEq hz w hw
  exact ⟨(c.edgeAtSource hz w).1 hw, congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem cc_edge_at {I J : Finset ι} {y : A.Regular I} {z : A.Regular J}
    (c : NormalModel A I J y z) (hy : y.val ∈ A.charts.bd I) (hz : z.val ∈ A.charts.bd J) :
    (⟨z, hz⟩ : BoundaryRegular A J) ∈ (c.edgeAt hz).source ∧
      (c.edgeAt hz) ⟨z, hz⟩ = ((⟨y, hy⟩ : BoundaryRegular A I), (0 : E A.lab (J \ I))) := by
  have he : (⟨z, hz⟩ : BoundaryRegular A J) ∈ (c.edgeAt hz).source :=
    (c.edgeAtSource hz _).2 c.atSource
  refine ⟨he, ?_⟩
  obtain ⟨_, h1, h2⟩ := cc_edge_apply A c hz _ he
  rw [c.atPoint] at h1 h2
  exact Prod.ext (Subtype.ext h1) h2

theorem cc_model_bd {I J : Finset ι} {y : A.Regular I} {z : A.Regular J}
    (c : NormalModel A I J y z) : z.val ∈ A.charts.bd J ↔ y.val ∈ A.charts.bd I := by
  have b := c.boundary z c.atSource
  rw [c.atPoint] at b
  exact b

theorem cc_comp : NormalComparisonComp A R := by
  intro u I J K hIJ hJK y z w pKJ pJI pKI cKJ cJI cKI
  have hIK := hIJ.trans hJK
  have hs := cc_dim A.lab hIJ hJK
  have hb3 : Function.Bijective (pointCross R u.leibniz (0 : E A.lab (J \ I))
      (0 : E A.lab (K \ J)) (dimE A.lab (J \ I)) (dimE A.lab (K \ J))) := by
    refine cc_obs_bij A.lab R u.leibniz (J \ I) ((K \ I) \ (J \ I)) (K \ J) ?_
      (u.obs (J \ I) (K \ I) (Finset.sdiff_subset_sdiff hJK (Finset.Subset.refl I)))
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hK, hI⟩, hJ⟩
      exact ⟨hK, fun h => hJ ⟨h, hI⟩⟩
    · rintro ⟨hK, hJ⟩
      exact ⟨⟨hK, fun h => hJ (hIJ h)⟩, fun h => hJ h.1⟩
  set χ := cc_chi A.lab hIJ hJK with hχdef
  have hχ : χ 0 = (0, 0) := rfl
  let ω : ObsLine A.lab (K \ I) R ≃ₗ[R]
      (ObsLine A.lab (J \ I) R ⊗[R] ObsLine A.lab (K \ J) R) :=
    (pointHomeomorph R χ 0 (dimE A.lab (K \ I))).trans
      (NormalProduct.inverseCross R u.leibniz (χ 0) (0 : E A.lab (J \ I)) (0 : E A.lab (K \ J))
        hχ _ _ _ hs hb3)
  -- the obstruction side
  have hobs : ∀ (a : ObsLine A.lab I R) (b : ObsLine A.lab (J \ I) R)
      (c : ObsLine A.lab (K \ J) R),
      (obsDecomposition A R u.toNormalProductLaws J K hJK).symm
          ((obsDecomposition A R u.toNormalProductLaws I J hIJ).symm (a ⊗ₜ[R] b) ⊗ₜ[R] c) =
        (obsDecomposition A R u.toNormalProductLaws I K hIK).symm (a ⊗ₜ[R] ω.symm (b ⊗ₜ[R] c)) := by
    intro a b c
    let e1 := (NormalProduct.coordinates A.lab hJK).toPartialHomeomorph
    let e0 := (NormalProduct.coordinates A.lab hIJ).toPartialHomeomorph
    let e2 := (NormalProduct.coordinates A.lab hIK).toPartialHomeomorph
    have m1 : (0 : E A.lab K) ∈ e1.source := Set.mem_univ _
    have m0 : (0 : E A.lab J) ∈ e0.source := Set.mem_univ _
    have m2 : (0 : E A.lab K) ∈ e2.source := Set.mem_univ _
    have h1 : e1 0 = (0, 0) := NormalProduct.coordinates_zero A.lab hJK
    have h0 : e0 0 = (0, 0) := NormalProduct.coordinates_zero A.lab hIJ
    have h2 : e2 0 = (0, 0) := NormalProduct.coordinates_zero A.lab hIK
    have hw2 : (0 : E A.lab K) ∈ (cc_compChart e1 e0 χ).source :=
      (cc_compChart_source e1 e0 χ _).2 ⟨m1, Set.mem_univ _⟩
    have hc2 := cc_compChart_point e1 e0 χ hχ (0 : E A.lab K) (0 : E A.lab J) (0 : E A.lab I) h1 h0
    have hfun : ∀ e, cc_compChart e1 e0 χ e = e2 e := by
      intro e
      refine Prod.ext (funext fun _ => rfl) ?_
      show χ.symm (χ (e2 e).2) = (e2 e).2
      exact χ.symm_apply_apply _
    have tr : ∀ {P Q : Finset ι} (h : P ⊆ Q) (t : ObsLine A.lab P R ⊗[R] ObsLine A.lab (Q \ P) R),
        (obsDecomposition A R u.toNormalProductLaws P Q h).symm t =
          (pointTransport R u.excision (NormalProduct.coordinates A.lab h).toPartialHomeomorph
              (0 : E A.lab Q) (Set.mem_univ _) (dimE A.lab Q)).symm
            ((NormalProduct.inverseCross R u.leibniz
              ((NormalProduct.coordinates A.lab h).toPartialHomeomorph 0) (0 : E A.lab P)
              (0 : E A.lab (Q \ P)) (NormalProduct.coordinates_zero A.lab h) (dimE A.lab Q)
              (dimE A.lab P) (dimE A.lab (Q \ P)) (NormalProduct.sum_dim A.lab h)
              (u.obs P Q h)).symm t) := by
      intro P Q h t
      refine (LinearEquiv.eq_symm_apply _).mpr ?_
      refine (cc_transport_homeo R u.excision _ _ _ _ _).trans ?_
      exact (pointHomeomorph R (NormalProduct.coordinates A.lab h) 0
        (dimE A.lab Q)).apply_symm_apply _
    rw [tr hIJ, tr hJK, tr hIK]
    refine (cc_transport_comp R u.excision u.leibniz e1 e0 χ hχ (0 : E A.lab K) m1
      (0 : E A.lab J) m0 (0 : E A.lab I) h1 h0 hw2 hc2 (dimE A.lab I) (dimE A.lab (J \ I))
      (dimE A.lab (K \ J)) (dimE A.lab (K \ I)) (dimE A.lab J) (dimE A.lab K) hs
      (NormalProduct.sum_dim A.lab hIJ) (NormalProduct.sum_dim A.lab hJK)
      (NormalProduct.sum_dim A.lab hIK) (u.obs I J hIJ) (u.obs J K hJK) (u.obs I K hIK) hb3
      a b c).trans ?_
    exact (cc_decomposition_compare R u.excision u.leibniz e2 (cc_compChart e1 e0 χ)
      (0 : E A.lab K) m2 hw2 (0 : E A.lab I) h2 hc2
      (fun e _ _ t ht => by
        rw [hfun e, ← add_smul, sub_add_cancel, one_smul] at ht
        exact ht)
      (fun e _ _ _ => by rw [hfun e])
      (dimE A.lab K) (dimE A.lab I) (dimE A.lab (K \ I)) (NormalProduct.sum_dim A.lab hIK)
      (u.obs I K hIK) (a ⊗ₜ[R] ω.symm (b ⊗ₜ[R] c))).symm
  -- the chart side
  have hchart : ∀ (a : chartLine A I y R) (b : ObsLine A.lab (J \ I) R)
      (c : ObsLine A.lab (K \ J) R),
      (chartDecomposition A R u.toNormalProductLaws J K hJK z w pKJ cKJ).symm
          ((chartDecomposition A R u.toNormalProductLaws I J hIJ y z pJI cJI).symm (a ⊗ₜ[R] b)
            ⊗ₜ[R] c) =
        (chartDecomposition A R u.toNormalProductLaws I K hIK y w pKI cKI).symm
          (a ⊗ₜ[R] ω.symm (b ⊗ₜ[R] c)) := by
    intro a b c
    by_cases hy : y.val ∈ A.charts.bd I
    · have hz : z.val ∈ A.charts.bd J := (cc_model_bd A cJI).2 hy
      have hw : w.val ∈ A.charts.bd K := (cc_model_bd A cKJ).2 hz
      obtain ⟨m1, h1⟩ := cc_edge_at A cKJ hz hw
      obtain ⟨m0, h0⟩ := cc_edge_at A cJI hy hz
      obtain ⟨m2, h2⟩ := cc_edge_at A cKI hy hw
      rw [chartDecomposition_symm_boundary A R u.toNormalProductLaws I J hIJ y z pJI cJI hy hz m0 h0
          (regDim_split_boundary A I J hIJ y hy) a b,
        chartDecomposition_symm_boundary A R u.toNormalProductLaws J K hJK z w pKJ cKJ hz hw m1 h1
          (regDim_split_boundary A J K hJK z hz),
        chartDecomposition_symm_boundary A R u.toNormalProductLaws I K hIK y w pKI cKI hy hw m2 h2
          (regDim_split_boundary A I K hIK y hy)]
      rw [eqToHom_cancel]
      refine congrArg _ ?_
      have hw2 : (⟨w, hw⟩ : BoundaryRegular A K) ∈
          (cc_compChart (cKJ.edgeAt hw) (cJI.edgeAt hz) χ).source :=
        (cc_compChart_source _ _ χ _).2 ⟨m1, by rw [h1]; exact m0⟩
      have hc2 := cc_compChart_point (cKJ.edgeAt hw) (cJI.edgeAt hz) χ hχ _ _ _ h1 h0
      refine (cc_transport_comp R u.excision u.leibniz (cKJ.edgeAt hw) (cJI.edgeAt hz) χ hχ
        ⟨w, hw⟩ m1 ⟨z, hz⟩ m0 ⟨y, hy⟩ h1 h0 hw2 hc2 (regDim A I - 1) (dimE A.lab (J \ I))
        (dimE A.lab (K \ J)) (dimE A.lab (K \ I)) (regDim A J - 1) (regDim A K - 1) hs
        (regDim_split_boundary A I J hIJ y hy) (regDim_split_boundary A J K hJK z hz)
        (regDim_split_boundary A I K hIK y hy) (u.boundary I J hIJ y z pJI cJI hy)
        (u.boundary J K hJK z w pKJ cKJ hz) (u.boundary I K hIK y w pKI cKI hy) hb3
        _ b c).trans ?_
      have geom : ∀ e : BoundaryRegular A K, e ∈ (cKI.edgeAt hw).source →
          e ∈ (cc_compChart (cKJ.edgeAt hw) (cJI.edgeAt hz) χ).source →
          (∀ t : unitInterval, (1 - (t : ℝ)) •
              (cc_compChart (cKJ.edgeAt hw) (cJI.edgeAt hz) χ e).2 +
              (t : ℝ) • ((cKI.edgeAt hw) e).2 = 0 → ((cKI.edgeAt hw) e).2 = 0) ∧
            (((cKI.edgeAt hw) e).2 = 0 →
              (cc_compChart (cKJ.edgeAt hw) (cJI.edgeAt hz) χ e).1 = ((cKI.edgeAt hw) e).1) := by
        intro e he he'
        obtain ⟨a1, a2⟩ := (cc_compChart_source _ _ χ _).1 he'
        obtain ⟨s1, f1, g1⟩ := cc_edge_apply A cKI hw e he
        obtain ⟨s2, f2, g2⟩ := cc_edge_apply A cKJ hw e a1
        obtain ⟨s3, f3, g3⟩ := cc_edge_apply A cJI hz _ a2
        rw [f2] at s3 f3 g3
        have M := cc_models A hIJ hJK cKJ cJI cKI e.val s1 s2 s3
        have eq2 : (cc_compChart (cKJ.edgeAt hw) (cJI.edgeAt hz) χ e).2 =
            χ.symm ((cJI.chart (cKJ.chart e.val).1).2, (cKJ.chart e.val).2) := by
          show χ.symm (((cJI.edgeAt hz) ((cKJ.edgeAt hw) e).1).2, ((cKJ.edgeAt hw) e).2) = _
          rw [g2, g3]
        rw [eq2, g1]
        refine ⟨M.1, fun h => ?_⟩
        apply Subtype.ext
        show ((cJI.edgeAt hz) ((cKJ.edgeAt hw) e).1).1.val = ((cKI.edgeAt hw) e).1.val
        rw [f3, f1]
        exact M.2 h
      exact (cc_decomposition_compare R u.excision u.leibniz (cKI.edgeAt hw)
        (cc_compChart (cKJ.edgeAt hw) (cJI.edgeAt hz) χ) ⟨w, hw⟩ m2 hw2 ⟨y, hy⟩ h2 hc2
        (fun e he he' => (geom e he he').1) (fun e he he' => (geom e he he').2)
        (regDim A K - 1) (regDim A I - 1) (dimE A.lab (K \ I))
        (regDim_split_boundary A I K hIK y hy) (u.boundary I K hIK y w pKI cKI hy) _).symm
    · have hz : z.val ∉ A.charts.bd J := mt (cc_model_bd A cJI).1 hy
      have hw : w.val ∉ A.charts.bd K := mt (cc_model_bd A cKJ).1 hz
      rw [chartDecomposition_symm_interior A R u.toNormalProductLaws I J hIJ y z pJI cJI hy hz
          (regDim_split A I J hIJ y) a b,
        chartDecomposition_symm_interior A R u.toNormalProductLaws J K hJK z w pKJ cKJ hz hw
          (regDim_split A J K hJK z),
        chartDecomposition_symm_interior A R u.toNormalProductLaws I K hIK y w pKI cKI hy hw
          (regDim_split A I K hIK y)]
      rw [eqToHom_cancel]
      refine congrArg _ ?_
      have hw2 : w ∈ (cc_compChart cKJ.chart cJI.chart χ).source :=
        (cc_compChart_source _ _ χ _).2 ⟨cKJ.atSource, by rw [cKJ.atPoint]; exact cJI.atSource⟩
      have hc2 := cc_compChart_point cKJ.chart cJI.chart χ hχ _ _ _ cKJ.atPoint cJI.atPoint
      refine (cc_transport_comp R u.excision u.leibniz cKJ.chart cJI.chart χ hχ w cKJ.atSource z
        cJI.atSource y cKJ.atPoint cJI.atPoint hw2 hc2 (regDim A I) (dimE A.lab (J \ I))
        (dimE A.lab (K \ J)) (dimE A.lab (K \ I)) (regDim A J) (regDim A K) hs
        (regDim_split A I J hIJ y) (regDim_split A J K hJK z) (regDim_split A I K hIK y)
        (u.interior I J hIJ y z pJI cJI hy) (u.interior J K hJK z w pKJ cKJ hz)
        (u.interior I K hIK y w pKI cKI hy) hb3 _ b c).trans ?_
      have geom : ∀ e : A.Regular K, e ∈ cKI.chart.source →
          e ∈ (cc_compChart cKJ.chart cJI.chart χ).source →
          (∀ t : unitInterval, (1 - (t : ℝ)) • (cc_compChart cKJ.chart cJI.chart χ e).2 +
              (t : ℝ) • (cKI.chart e).2 = 0 → (cKI.chart e).2 = 0) ∧
            ((cKI.chart e).2 = 0 →
              (cc_compChart cKJ.chart cJI.chart χ e).1 = (cKI.chart e).1) := by
        intro e he he'
        obtain ⟨a1, a2⟩ := (cc_compChart_source _ _ χ _).1 he'
        exact cc_models A hIJ hJK cKJ cJI cKI e he a1 a2
      exact (cc_decomposition_compare R u.excision u.leibniz cKI.chart
        (cc_compChart cKJ.chart cJI.chart χ) w cKI.atSource hw2 y cKI.atPoint hc2
        (fun e he he' => (geom e he he').1) (fun e he he' => (geom e he he').2)
        (regDim A K) (regDim A I) (dimE A.lab (K \ I)) (regDim_split A I K hIK y)
        (u.interior I K hIK y w pKI cKI hy) _).symm
  have key : ∀ f, normalExtension A R u.toNormalProductLaws I K hIK y w pKI cKI f =
      normalExtension A R u.toNormalProductLaws J K hJK z w pKJ cKJ
        (normalExtension A R u.toNormalProductLaws I J hIJ y z pJI cJI f) := by
    intro f
    refine LinearMap.ext fun o => ?_
    obtain ⟨t, rfl⟩ := (obsDecomposition A R u.toNormalProductLaws J K hJK).symm.surjective o
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul o' c =>
      obtain ⟨t', rfl⟩ := (obsDecomposition A R u.toNormalProductLaws I J hIJ).symm.surjective o'
      induction t' using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]
      | tmul a b =>
        have L : normalExtension A R u.toNormalProductLaws I K hIK y w pKI cKI f
            ((obsDecomposition A R u.toNormalProductLaws J K hJK).symm
              ((obsDecomposition A R u.toNormalProductLaws I J hIJ).symm (a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
            (chartDecomposition A R u.toNormalProductLaws I K hIK y w pKI cKI).symm
              (f a ⊗ₜ[R] ω.symm (b ⊗ₜ[R] c)) := by
          rw [hobs]
          show (chartDecomposition A R u.toNormalProductLaws I K hIK y w pKI cKI).symm
            (TensorProduct.map f LinearMap.id (obsDecomposition A R u.toNormalProductLaws I K hIK
              ((obsDecomposition A R u.toNormalProductLaws I K hIK).symm
                (a ⊗ₜ[R] ω.symm (b ⊗ₜ[R] c))))) = _
          rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        have inner : normalExtension A R u.toNormalProductLaws I J hIJ y z pJI cJI f
            ((obsDecomposition A R u.toNormalProductLaws I J hIJ).symm (a ⊗ₜ[R] b)) =
            (chartDecomposition A R u.toNormalProductLaws I J hIJ y z pJI cJI).symm
              (f a ⊗ₜ[R] b) := by
          show (chartDecomposition A R u.toNormalProductLaws I J hIJ y z pJI cJI).symm
            (TensorProduct.map f LinearMap.id (obsDecomposition A R u.toNormalProductLaws I J hIJ
              ((obsDecomposition A R u.toNormalProductLaws I J hIJ).symm (a ⊗ₜ[R] b)))) = _
          rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        rw [L]
        refine (hchart (f a) b c).symm.trans ?_
        show _ = (chartDecomposition A R u.toNormalProductLaws J K hJK z w pKJ cKJ).symm
          (TensorProduct.map (normalExtension A R u.toNormalProductLaws I J hIJ y z pJI cJI f)
            LinearMap.id (obsDecomposition A R u.toNormalProductLaws J K hJK
              ((obsDecomposition A R u.toNormalProductLaws J K hJK).symm
                ((obsDecomposition A R u.toNormalProductLaws I J hIJ).symm (a ⊗ₜ[R] b) ⊗ₜ[R] c))))
        rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply, inner]
  refine LinearEquiv.ext fun g => ?_
  unfold NormalComparison
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  show g = normalExtension A R u.toNormalProductLaws I K hIK y w pKI cKI _
  rw [key]
  have e1 : ∀ x, normalExtension A R u.toNormalProductLaws I J hIJ y z pJI cJI
      ((LinearEquiv.ofBijective _ (u.extension_bijective I J hIJ y z pJI cJI)).symm x) = x :=
    fun x => (LinearEquiv.ofBijective _
      (u.extension_bijective I J hIJ y z pJI cJI)).apply_symm_apply x
  have e2 : ∀ x, normalExtension A R u.toNormalProductLaws J K hJK z w pKJ cKJ
      ((LinearEquiv.ofBijective _ (u.extension_bijective J K hJK z w pKJ cKJ)).symm x) = x :=
    fun x => (LinearEquiv.ofBijective _
      (u.extension_bijective J K hJK z w pKJ cKJ)).apply_symm_apply x
  rw [e1, e2]

end Laws

end ImplicitAtlas.Full.GA.Impl.ComparisonComp

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

/-- The normal comparison of Pardon Def 4.1.3 composes along `I ⊆ J ⊆ K`. -/
theorem comparisonComp (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type)
    [CommRing R] : ImplicitAtlas.Full.GA.NormalComparisonComp A R :=
  ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp A R

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
