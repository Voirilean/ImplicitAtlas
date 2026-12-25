import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison.Fold
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Proof

/-!
# Local generators of `H⁰F•`

At every point of `M° ∪ N°` there are arbitrarily small classes of `H⁰F•` on a compact
neighbourhood which give generators of `o_M` at all nearby interior points and which generate the
stalk at the point.  At points of `N°` they are constructed by folding a half ball onto the
boundary (`fold_gen`).
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

set_option quotPrecheck false

local notation "PRel" => ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel

variable (R : Type) [CommRing R]

/-! ## Relative cycle conditions -/

theorem rel_bd {X : Type} [TopologicalSpace X] (k : ℕ) (β : singularChain R X (k+1)) :
    PRel R (∅ : Set X) k (bd R k β) := by
  cases k with
  | zero => exact rel_zero _ _
  | succ m =>
    rw [rel_succ, bd_bd]
    exact zero_mem _

theorem rel_sub_space {X : Type} [TopologicalSpace X] {A U : Set X} (k : ℕ)
    (c : singularChain R ↥U k) (c' : singularChain R X k) (e : push R k (incl U) c = c')
    (h : PRel R A k c') : PRel R (incl U ⁻¹' A) k c := by
  cases k with
  | zero => exact rel_zero _ _
  | succ m =>
    rw [rel_succ] at h ⊢
    refine supp_reflect R U A m _ ?_
    rw [← push_bd, e]
    exact h

theorem cont_symm (p : ℕ) {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    (e : PartialHomeomorph M (EuclideanHalfSpace (p+1))) (f : X → Eu p) (hf : Continuous f)
    (h0 : ∀ x, 0 ≤ f x 0) (ht : ∀ x, (⟨f x, h0 x⟩ : EuclideanHalfSpace (p+1)) ∈ e.target) :
    Continuous (fun x => e.symm ⟨f x, h0 x⟩) :=
  e.continuousOn_symm.comp_continuous (Continuous.subtype_mk hf h0) ht

variable (p : ℕ) {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (p+1)) M] (N : Set M)

local notation "II" => ↥(interiorPoints (p+1) M)
local notation "jI" => interiorInclusion (p+1) M

theorem bd_sum3 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : ℕ) (f : C(X, Y))
    (t : R) (a2 a : singularChain R X p) (b2 b : singularChain R Y (p+1))
    (α' : singularChain R X (p+1)) :
    bd R p (b2 + t • b + push R (p+1) f α') =
      (push R p f a2 + bd R p b2) + t • (push R p f a + bd R p b) -
        push R p f (a2 + t • a - bd R p α') := by
  rw [map_add, map_add, map_smul, push_bd, map_sub, map_add, map_smul, smul_add]
  abel

/-- A local generator at `q0` expressing the class `u` of the stalk at `q0`. -/
def LocalGen (hN : N ⊆ boundaryPoints (p+1) M) (q0 : M) (V : Opens M) (u : H0 R p N {q0}) :
    Prop :=
  ∃ (L : KSet M) (U : Opens M) (hUL : U.1 ⊆ L.1) (h : H0 R p N L.1), q0 ∈ U ∧
    U.1 ⊆ interior L.1 ∧ U ≤ V ∧ _root_.IsPreconnected (pre p U).1 ∧
    (∀ (q : II) (hq : q ∈ pre p U),
      IsGen R (evP R (p+1) (pre p U) q hq (sig R p N hN L.1 U hUL h))) ∧
    (∀ hm : {q0} ⊆ L.1, ∃ t : R, u = t • resS R p N L.1 {q0} hm h)

theorem localGen_int (hNc : IsClosed N) (hN : N ⊆ boundaryPoints (p+1) M) (q0 : M)
    (hint : q0 ∈ interiorPoints (p+1) M) (V : Opens M) (hV : q0 ∈ V) (u : H0 R p N {q0}) :
    LocalGen R p N hN q0 V u := by
  let q : II := ⟨q0, hint⟩
  obtain ⟨iso⟩ := interior_point_line R p q
  have hg : IsGen R (iso.symm 1) := by
    have h : (fun r : R => r • iso.symm 1) = iso.symm := by
      funext r
      rw [← map_smul, smul_eq_mul, mul_one]
    unfold IsGen
    rw [h]
    exact iso.symm.bijective
  let C : KSet II := ⟨{q}, isCompact_singleton⟩
  have e1 : (jK p C).1 = {q0} := jK_point p q
  have i1 : ({q0} : Set M) ⊆ (jK p C).1 := by rw [e1]
  have i2 : (jK p C).1 ⊆ {q0} := by rw [e1]
  let u1 : H0 R p N {q0} := resS R p N (jK p C).1 {q0} i1 (EE R p N C (iso.symm 1))
  have hu1 : IsGen R u1 := (isGen_map R _ (resS_bij R p N _ _ i1 i2) _).mpr
    ((isGen_map R _ (EE_bij R p N hN C) _).mpr hg)
  obtain ⟨Lc, hLc, hh, h0, e0⟩ := cont_surj R p N hNc ⟨{q0}, isCompact_singleton⟩ u1
  obtain ⟨ψ, hψ, hψ0⟩ := interior_charts (p+1) M q
  have hj := (interiorInclusion_isOpenEmbedding (p+1) M).comp hψ
  let O : Set (EuclideanSpace ℝ (Fin (p+1))) := (fun v => jI (ψ v)) ⁻¹' (interior Lc.1 ∩ V.1)
  have hO : IsOpen O := (isOpen_interior.inter V.2).preimage hj.continuous
  have h0O : (0 : EuclideanSpace ℝ (Fin (p+1))) ∈ O := by
    show jI (ψ 0) ∈ interior Lc.1 ∩ V.1
    rw [hψ0]
    exact ⟨hLc (mem_singleton q0), hV⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO 0 h0O
  let U : Opens M := ⟨(fun v => jI (ψ v)) '' ball 0 ε, hj.isOpenMap _ isOpen_ball⟩
  have hUsub : U.1 ⊆ interior Lc.1 ∩ V.1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hεO hv
  have hUL : U.1 ⊆ Lc.1 := fun z hz => interior_subset (hUsub hz).1
  have hpre : (pre p U).1 = ψ '' ball 0 ε := by
    ext z
    constructor
    · rintro ⟨v, hv, e⟩
      exact ⟨v, hv, jI_inj p e⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
  have hconn : _root_.IsPreconnected (pre p U).1 := by
    rw [hpre]
    exact (convex_ball _ _).isPreconnected.image ψ ψ.continuous.continuousOn
  have hq0U : q0 ∈ U := ⟨0, mem_ball_self hε, by
    show jI (ψ 0) = q0
    rw [hψ0]
    rfl⟩
  have hqU : q ∈ pre p U := hq0U
  have hgenq : IsGen R (evP R (p+1) (pre p U) q hqU (sig R p N hN Lc.1 U hUL h0)) := by
    refine (isGen_evP_iff R p N hN Lc.1 U hUL q hqU h0 q0 rfl hh).mpr ?_
    rw [e0]
    exact hu1
  refine ⟨Lc, U, hUL, h0, hq0U, fun z hz => (hUsub hz).1, fun z hz => (hUsub hz).2, hconn,
    fun q' hq' => gen_everywhere R p (pre p U) hconn _ q hqU hgenq q' hq', fun hm => ?_⟩
  obtain ⟨t, ht⟩ := hu1.surjective u
  refine ⟨t, ?_⟩
  have e2 : resS R p N Lc.1 {q0} hm h0 = u1 := e0
  rw [e2]
  exact ht.symm

theorem localGen_bdry (hNt : IsTameBoundarySubmanifold (p+1) M N) (q0 : M)
    (hint : q0 ∉ interiorPoints (p+1) M) (hrel : q0 ∈ relativeInterior (p+1) M N)
    (V : Opens M) (hV : q0 ∈ V) (u : H0 R p N {q0}) : LocalGen R p N hNt.1 q0 V u := by
  have hNc : IsClosed N := hNt.2.1
  have hN : N ⊆ boundaryPoints (p+1) M := hNt.1
  obtain ⟨_, V', hV', hqV', hV'N⟩ := hrel
  obtain ⟨Lc, hLc, hhc, hc0, ec⟩ := cont_surj R p N hNc ⟨{q0}, isCompact_singleton⟩ u
  obtain ⟨e, he, hqs⟩ : ∃ e ∈ atlas (EuclideanHalfSpace (p+1)) M, q0 ∈ e.source :=
    ⟨chartAt _ q0, chart_mem_atlas _ q0, mem_chart_source _ q0⟩
  have hc00 : (e q0).1 0 = 0 := ImplicitAtlas.Full.XP.ReliefStalks.chart_coord_zero_of_not_interior e he hqs hint
  set c : Eu p := (e q0).1 with hc
  let G : Set M := interior Lc.1 ∩ V.1 ∩ V'
  have hG : IsOpen G := (isOpen_interior.inter V.2).inter hV'
  have hqG : q0 ∈ G := ⟨⟨hLc (mem_singleton q0), hV⟩, hqV'⟩
  obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.mp (e.isOpen_inter_preimage_symm hG)
  have hcO : c ∈ O := by
    have : e q0 ∈ e.target ∩ e.symm ⁻¹' G := ⟨e.map_source hqs, by
      show e.symm (e q0) ∈ G
      rw [e.left_inv hqs]
      exact hqG⟩
    rw [← hOT] at this
    exact this
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO c hcO
  obtain ⟨ρ, hρ, hρε⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 4 * ρ < ε :=
    ⟨ε / 5, by linarith, by linarith⟩
  have h4 : ∀ (y : Eu p) (hy : 0 ≤ y 0), ‖y - c‖ ≤ 4 * ρ →
      (⟨y, hy⟩ : EuclideanHalfSpace (p+1)) ∈ e.target ∧ e.symm ⟨y, hy⟩ ∈ G := by
    intro y hy h
    have h1 : y ∈ O := hεO (by rw [mem_ball_iff_norm]; linarith)
    have h2 : (⟨y, hy⟩ : EuclideanHalfSpace (p+1)) ∈ Subtype.val ⁻¹' O := h1
    rw [hOT] at h2
    exact h2
  -- the folding map
  have hf0 : ∀ x : Wset p c ρ, 0 ≤ fold p ρ x.1 0 := fun x => by
    rw [fold_zero]
    exact le_max_right _ _
  have hft : ∀ x : Wset p c ρ, ‖fold p ρ x.1 - c‖ ≤ 4 * ρ := fun x => by
    have h : ‖fold p ρ x.1 - c‖ < 3 * ρ := x.2
    linarith
  let g : C(Wset p c ρ, M) := ⟨fun x => e.symm ⟨fold p ρ x.1, hf0 x⟩,
    cont_symm p e _ ((continuous_fold p ρ).comp continuous_subtype_val) hf0
      (fun x => (h4 _ (hf0 x) (hft x)).1)⟩
  have hgs : ∀ x, g x ∈ e.source := fun x => e.map_target (h4 _ (hf0 x) (hft x)).1
  have hge : ∀ x, (e (g x)).1 = fold p ρ x.1 := fun x => by
    show (e (e.symm ⟨fold p ρ x.1, hf0 x⟩)).1 = _
    rw [e.right_inv (h4 _ (hf0 x) (hft x)).1]
  -- the compactum and the open set
  let K' : Set (EuclideanHalfSpace (p+1)) := Subtype.val ⁻¹' closedBall c (2 * ρ)
  have hK' : IsCompact K' := by
    have h : Topology.IsClosedEmbedding (Subtype.val : EuclideanHalfSpace (p+1) → Eu p) :=
      (isClosed_le continuous_const (cont_zero_coord p)).isClosedEmbedding_subtypeVal
    exact h.isCompact_preimage (isCompact_closedBall _ _)
  have hK't : K' ⊆ e.target := fun y hy => by
    have h : ‖y.1 - c‖ ≤ 2 * ρ := mem_closedBall_iff_norm.mp hy
    exact (h4 y.1 y.2 (by linarith)).1
  let L : KSet M := ⟨e.symm '' K', hK'.image_of_continuousOn (e.continuousOn_symm.mono hK't)⟩
  have memL : ∀ z, z ∈ L.1 ↔ z ∈ e.source ∧ ‖(e z).1 - c‖ ≤ 2 * ρ := by
    intro z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_target (hK't hy), ?_⟩
      rw [e.right_inv (hK't hy)]
      exact mem_closedBall_iff_norm.mp hy
    · rintro ⟨hz, h⟩
      exact ⟨e z, mem_closedBall_iff_norm.mpr h, e.left_inv hz⟩
  have hLG : ∀ z, z ∈ e.source → ‖(e z).1 - c‖ ≤ 4 * ρ → z ∈ G := fun z hz h => by
    have h' := (h4 (e z).1 (e z).2 h).2
    rwa [show (⟨(e z).1, (e z).2⟩ : EuclideanHalfSpace (p+1)) = e z from rfl, e.left_inv hz] at h'
  let U : Opens M := ⟨e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball c ρ),
    e.isOpen_inter_preimage (isOpen_ball.preimage continuous_subtype_val)⟩
  have memU : ∀ z, z ∈ U ↔ z ∈ e.source ∧ ‖(e z).1 - c‖ < ρ := fun z => by
    show z ∈ e.source ∧ (e z).1 ∈ ball c ρ ↔ _
    rw [mem_ball_iff_norm]
  have hUL : U.1 ⊆ L.1 := fun z hz =>
    (memL z).mpr ⟨((memU z).mp hz).1, by linarith [((memU z).mp hz).2]⟩
  have hUi : U.1 ⊆ interior L.1 := interior_maximal hUL U.2
  have hUV : U ≤ V := fun z hz =>
    (hLG z ((memU z).mp hz).1 (by linarith [((memU z).mp hz).2])).1.2
  have hLc' : L.1 ⊆ Lc.1 := fun z hz => interior_subset
    (hLG z ((memL z).mp hz).1 (by linarith [((memL z).mp hz).2])).1.1
  have hq0U : q0 ∈ U := (memU q0).mpr ⟨hqs, by
    show ‖c - c‖ < ρ
    rw [sub_self, norm_zero]
    exact hρ⟩
  have gV1 : ∀ x : Wset p c ρ, x.1 0 < ρ → g x ∈ N := fun x hx => by
    have h0' : (e (g x)).1 0 = 0 := by rw [hge, fold_zero, max_eq_right (by linarith)]
    have hni : g x ∉ interiorPoints (p+1) M := fun h => by
      have h1 := (ImplicitAtlas.Full.XP.ReliefStalks.interiorPoints_iff_chart e he (hgs x)).mp h
      rw [h0'] at h1
      exact lt_irrefl _ h1
    have hG' := hLG (g x) (hgs x) (by rw [hge]; exact hft x)
    exact hV'N ⟨hG'.2, hni⟩
  have gV2 : ∀ x : Wset p c ρ, 2 * ρ < ‖fold p ρ x.1 - c‖ → g x ∉ L.1 := fun x hx h => by
    have h1 := ((memL _).mp h).2
    rw [hge] at h1
    linarith
  -- the chains of the fold lemma
  obtain ⟨β, hβW, z1, hz1, z2, hz2, hbd, hgen, hsplit⟩ := fold_gen R p c ρ hc00 hρ
  have hV1W : V1set p c ρ ⊆ Wset p c ρ := inter_subset_left
  have hV2W : V2set p c ρ ⊆ Wset p c ρ := fun x hx => hx.2
  obtain ⟨β', hβ'⟩ := supp_le_range R _ _ hβW
  obtain ⟨z1w, hz1w⟩ := supp_le_range R _ _ (supp_mono hV1W _ hz1)
  obtain ⟨z2w, hz2w⟩ := supp_le_range R _ _ (supp_mono hV2W _ hz2)
  have hbd' : bd R p β' = z1w + z2w := by
    apply push_inj (incl (Wset p c ρ)) Subtype.val_injective
    rw [← push_bd, hβ', map_add, hz1w, hz2w, hbd]
  let A1 : Set (Wset p c ρ) := incl (Wset p c ρ) ⁻¹' V1set p c ρ
  let A2 : Set (Wset p c ρ) := incl (Wset p c ρ) ⁻¹' V2set p c ρ
  have hz1A : z1w ∈ supp R A1 p := supp_reflect R _ _ p z1w (by rw [hz1w]; exact hz1)
  have hz2A : z2w ∈ supp R A2 p := supp_reflect R _ _ p z2w (by rw [hz2w]; exact hz2)
  obtain ⟨z1v, hz1v⟩ := supp_le_range R A1 p hz1A
  have hN1 : ∀ x : A1, g x.1 ∈ N := fun x => gV1 x.1 x.2.2
  let gN : C(A1, N) := ⟨fun x => ⟨g x.1, hN1 x⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨a, ha⟩ : ∃ a : singularChain R ↥N p, a = -(push R p gN z1v) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : singularChain R M (p+1), b = push R (p+1) g β' := ⟨_, rfl⟩
  have hval : push R p (valN N) a = -(push R p g z1w) := by
    rw [ha, map_neg, ← push_comp, ← hz1v, ← push_comp]
    rfl
  have hgz2 : push R p g z2w ∈ supp R L.1ᶜ p :=
    push_supp g (A := A2) (B := L.1ᶜ) (fun x hx => gV2 x hx.1) hz2A
  have hab : push R p (valN N) a + bd R p b = push R p g z2w := by
    rw [hval, hb, push_bd, hbd', map_add]
    abel
  have hNL : Set.MapsTo gN (incl A1 ⁻¹' A2) ((Subtype.val : ↥N → M) ⁻¹' L.1)ᶜ :=
    fun x hx => gV2 x.1 hx.1
  have h12 : PRel R A2 p z1w := by
    have s := rel_add (rel_mono (empty_subset A2) (rel_bd R p β'))
      (rel_smul (-1 : R) (rel_of_supp hz2A))
    rw [hbd', neg_one_smul, add_neg_cancel_right] at s
    exact s
  have haP : PRel R ((Subtype.val : ↥N → M) ⁻¹' L.1)ᶜ p a := by
    have s := rel_smul (-1 : R) (pm_cl (R := R) gN hNL (rel_sub_space R p z1v z1w hz1v h12)).1
    rw [neg_one_smul] at s
    rw [ha]
    exact s
  have hcond : Cond R p N L.1 a b := ⟨haP, by rw [hab]; exact hgz2⟩
  -- an interior point near `q0`
  let y1 : Eu p := c + (ρ / 2) • e0 p
  have hy10 : y1 0 = ρ / 2 := by
    show (c + (ρ / 2) • e0 p) 0 = _
    rw [add_smul_e0_zero, hc00, zero_add]
  have hy1n : ‖y1 - c‖ = ρ / 2 := by
    show ‖c + (ρ / 2) • e0 p - c‖ = _
    rw [add_sub_cancel_left, norm_smul, norm_e0, mul_one,
      Real.norm_of_nonneg (show 0 ≤ ρ / 2 by linarith)]
  have hy1p : 0 ≤ y1 0 := by rw [hy10]; linarith
  have hy1t := (h4 y1 hy1p (by rw [hy1n]; linarith)).1
  let z : M := e.symm ⟨y1, hy1p⟩
  have hzs : z ∈ e.source := e.map_target hy1t
  have hze : (e z).1 = y1 := by
    show (e (e.symm ⟨y1, hy1p⟩)).1 = _
    rw [e.right_inv hy1t]
  have hzint : z ∈ interiorPoints (p+1) M :=
    (ImplicitAtlas.Full.XP.ReliefStalks.interiorPoints_iff_chart e he hzs).mpr (by rw [hze, hy10]; linarith)
  let q1 : II := ⟨z, hzint⟩
  have hzU : z ∈ U := (memU z).mpr ⟨hzs, by rw [hze, hy1n]; linarith⟩
  have hq1U : q1 ∈ pre p U := hzU
  have hconn : _root_.IsPreconnected (pre p U).1 := by
    rw [← (Topology.IsInducing.subtypeVal).isPreconnected_image]
    let S : Set (Eu p) := ball c ρ ∩ {y | 0 < y 0}
    have hS : Convex ℝ S := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun x : Eu p => x 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
    have hS0 : ∀ y : S, 0 ≤ y.1 0 := fun y => le_of_lt y.2.2
    have hSt : ∀ y : S, (⟨y.1, hS0 y⟩ : EuclideanHalfSpace (p+1)) ∈ e.target := fun y =>
      (h4 _ _ (by have h := mem_ball_iff_norm.mp y.2.1; linarith)).1
    let φ : S → M := fun y => e.symm ⟨y.1, hS0 y⟩
    have hφ : Continuous φ := cont_symm p e _ continuous_subtype_val hS0 hSt
    have himg : Subtype.val '' (pre p U).1 = range φ := by
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩
        have h1 := (memU _).mp (show (w'.1 : M) ∈ U from hw')
        have h2 := (ImplicitAtlas.Full.XP.ReliefStalks.interiorPoints_iff_chart e he h1.1).mp w'.2
        exact ⟨⟨(e w'.1).1, mem_ball_iff_norm.mpr h1.2, h2⟩, e.left_inv h1.1⟩
      · rintro ⟨y, rfl⟩
        have hys : φ y ∈ e.source := e.map_target (hSt y)
        have hye : (e (φ y)).1 = y.1 := by
          show (e (e.symm ⟨y.1, hS0 y⟩)).1 = _
          rw [e.right_inv (hSt y)]
        have hyint : φ y ∈ interiorPoints (p+1) M :=
          (ImplicitAtlas.Full.XP.ReliefStalks.interiorPoints_iff_chart e he hys).mpr (by rw [hye]; exact y.2.2)
        refine ⟨⟨φ y, hyint⟩, ?_, rfl⟩
        show φ y ∈ U
        exact (memU _).mpr ⟨hys, by rw [hye]; exact mem_ball_iff_norm.mp y.2.1⟩
    rw [himg]
    haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
    exact isPreconnected_range hφ
  have hzN : (Subtype.val : ↥N → M) ⁻¹' {z} = ∅ := eq_empty_of_forall_not_mem fun n hn => by
    have h : n.1 = z := hn
    exact hN n.2 (h ▸ hzint)
  have hzL : ({z} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (hUL hzU)
  have hgenq : IsGen R (evP R (p+1) (pre p U) q1 hq1U
      (sig R p N hN L.1 U hUL (kl R p N L.1 a b))) := by
    refine (isGen_evP_iff R p N hN L.1 U hUL q1 hq1U (kl R p N L.1 a b) z rfl hzL).mpr ?_
    rw [resS_kl R p N L.1 {z} hzL hcond]
    have hc' := cond_mono R p N L.1 {z} hzL hcond
    have haz : push R p (valN N) a ∈ supp R {z}ᶜ p := by
      refine push_supp (valN N) (A := univ) (B := {z}ᶜ) (fun n _ h => ?_) (mem_supp_univ R _ _)
      have h' : n.1 = z := h
      exact hN n.2 (h' ▸ hzint)
    have hca : Cond R p N {z} a 0 := ⟨hc'.1, by rw [map_zero, add_zero]; exact haz⟩
    have hbz : PRel R {z}ᶜ (p+1) b := by
      rw [rel_succ]
      have h := sub_mem hc'.2 haz
      rwa [add_sub_cancel_left] at h
    have s := kl_add R p N {z} hca ((cond_zero_iff R p N {z} b).mpr hbz)
    rw [add_zero, zero_add] at s
    have ha0 : kl R p N {z} a 0 = 0 := by
      refine (kl_eq_zero_iff R p N {z} hca).mpr ⟨0, 0, ?_, ?_⟩
      · rw [map_zero, sub_zero, hzN, compl_empty]
        exact mem_supp_univ R _ _
      · rw [map_zero, map_zero, add_zero, add_zero]
        exact zero_mem _
    rw [s, ha0, zero_add, ← io_cl R p N {z} hbz]
    refine (isGen_map R _ (io_bij R p N {z} hzN) _).mpr ?_
    obtain ⟨qc, hqc⟩ : ∃ qc : Eu p, qc = qq p c ρ := ⟨_, rfl⟩
    have hqW : qc ∈ Wset p c ρ := hqc ▸ B_sub_W p c ρ hρ (qq_mem p c ρ hc00 hρ)
    let w : Wset p c ρ := ⟨qc, hqW⟩
    let Aq : Set (Wset p c ρ) := {w}ᶜ
    have hAq : Aq = incl (Wset p c ρ) ⁻¹' {qc}ᶜ := by
      ext x
      exact not_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have hVq : V1set p c ρ ∪ V2set p c ρ ⊆ {qc}ᶜ := by
      rw [union_eq p c ρ hρ]
      rintro x ⟨_, hx⟩ h
      rw [mem_singleton_iff] at h
      rw [h, hqc] at hx
      exact hx (qq_mem p c ρ hc00 hρ)
    have hβA : PRel R Aq (p+1) β' := by
      rw [rel_succ, hAq]
      refine supp_reflect R _ _ p _ ?_
      rw [← push_bd, hβ', hbd]
      exact supp_mono hVq _ (add_mem (supp_mono subset_union_left _ hz1)
        (supp_mono subset_union_right _ hz2))
    have hclA : IsGen R (cl R Aq (p+1) β') := by
      have hm : MapsTo (incl (Wset p c ρ)) Aq {qc}ᶜ := fun x hx h => hx (Subtype.ext h)
      have hex := emb_bij (R := R) (incl (Wset p c ρ))
        (isOpen_Wset p c ρ).isOpenEmbedding_subtypeVal {qc} isClosed_singleton
        (singleton_subset_iff.mpr ⟨w, rfl⟩) Aq hAq hm (p+1)
      have h1 := pm_cl (R := R) (incl (Wset p c ρ)) hm hβA
      rw [hβ'] at h1
      refine (isGen_map R _ hex _).mp ?_
      rw [h1.2, hqc]
      exact hgen
    have hgq : ∀ x : Wset p c ρ, g x = z → x = w := fun x hx => by
      have h1 : fold p ρ x.1 = y1 := by rw [← hge x, hx, hze]
      have h2 : ρ < x.1 0 := by
        have h3 := congrArg (fun v : Eu p => v 0) h1
        simp only [fold_zero, hy10] at h3
        by_contra h5
        rw [max_eq_right (by linarith)] at h3
        linarith
      rw [fold_ge p ρ _ h2.le, sub_eq_iff_eq_add] at h1
      apply Subtype.ext
      show x.1 = qc
      rw [h1, hqc]
      show c + (ρ / 2) • e0 p + ρ • e0 p = c + (3 * ρ / 2) • e0 p
      module
    have hgm : MapsTo g Aq {z}ᶜ := fun x hx h => hx (hgq x h)
    have hpm := pm_cl (R := R) g hgm hβA
    rw [hb, ← hpm.2]
    refine (isGen_map R _ ?_ _).mpr hclA
    -- `g` excises a neighbourhood of `qq`
    let Wp : Set (Wset p c ρ) := {x | ρ < x.1 0}
    have hWp : IsOpen Wp :=
      isOpen_lt continuous_const ((cont_zero_coord p).comp continuous_subtype_val)
    let Ap : Set Wp := incl Wp ⁻¹' {w}ᶜ
    have hwp : w ∈ Wp := by
      show ρ < qc 0
      rw [hqc]
      show ρ < (c + (3 * ρ / 2) • e0 p) 0
      rw [add_smul_e0_zero, hc00]
      linarith
    have hm1 : MapsTo (incl Wp) Ap Aq := fun _ hx => hx
    have b1 : Function.Bijective (pm (R := R) Ap Aq (incl Wp) hm1 (p+1)) :=
      emb_bij (R := R) (incl Wp) hWp.isOpenEmbedding_subtypeVal {w} isClosed_singleton
        (singleton_subset_iff.mpr ⟨⟨w, hwp⟩, rfl⟩) Ap rfl hm1 (p+1)
    have hfw : ∀ x : Wp, fold p ρ x.1.1 = x.1.1 - ρ • e0 p := fun x =>
      fold_ge p ρ _ (le_of_lt x.2)
    have hgw : g w = z := by
      have h : fold p ρ qc = y1 := by
        rw [fold_ge p ρ qc (le_of_lt hwp), hqc]
        show c + (3 * ρ / 2) • e0 p - ρ • e0 p = c + (ρ / 2) • e0 p
        module
      show e.symm ⟨fold p ρ qc, _⟩ = e.symm ⟨y1, _⟩
      exact congrArg e.symm (Subtype.ext h)
    have hAp : Ap = (g.comp (incl Wp)) ⁻¹' {z}ᶜ := by
      ext x
      refine not_congr ⟨fun h => ?_, fun h => hgq _ h⟩
      show g x.1 = z
      rw [show x.1 = w from h, hgw]
    have hm2 : MapsTo (g.comp (incl Wp)) Ap {z}ᶜ := fun x hx h => hx (hgq _ h)
    have hemb : IsOpenEmbedding (g.comp (incl Wp)) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap (g.comp (incl Wp)).continuous
        (fun x y hxy => ?_) (fun s hs => ?_)
      · have h : fold p ρ x.1.1 = fold p ρ y.1.1 := by
          rw [← hge x.1, ← hge y.1]
          exact congrArg (fun m => (e m).1) hxy
        rw [hfw, hfw, sub_left_inj] at h
        exact Subtype.ext (Subtype.ext h)
      · obtain ⟨s1, hs1, rfl⟩ := isOpen_induced_iff.mp hs
        obtain ⟨s2, hs2, rfl⟩ := isOpen_induced_iff.mp hs1
        let T : Set (Eu p) := {v | v + ρ • e0 p ∈ s2 ∧ v + ρ • e0 p ∈ Wset p c ρ ∧ 0 < v 0}
        have hsh : Continuous fun v : Eu p => v + ρ • e0 p := continuous_id.add continuous_const
        have hT : IsOpen T := (hs2.preimage hsh).inter
          (((isOpen_Wset p c ρ).preimage hsh).inter
            (isOpen_lt continuous_const (cont_zero_coord p)))
        have himg : (g.comp (incl Wp)) '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' s2)) =
            e.source ∩ e ⁻¹' (Subtype.val ⁻¹' T) := by
          ext m
          constructor
          · rintro ⟨x, hx, rfl⟩
            have h1 : (e (g x.1)).1 = x.1.1 - ρ • e0 p := by rw [hge, hfw]
            have h2 : (e (g x.1)).1 + ρ • e0 p = x.1.1 := by rw [h1, sub_add_cancel]
            refine ⟨hgs x.1, ?_⟩
            show (e (g x.1)).1 + ρ • e0 p ∈ s2 ∧ (e (g x.1)).1 + ρ • e0 p ∈ Wset p c ρ ∧
              0 < (e (g x.1)).1 0
            refine ⟨by rw [h2]; exact hx, by rw [h2]; exact x.1.2, ?_⟩
            have h3 := congrArg (fun v : Eu p => v 0) h2
            simp only [add_smul_e0_zero] at h3
            have h4' : ρ < x.1.1 0 := x.2
            linarith
          · rintro ⟨hm, h1, h2, h3⟩
            have h5 : ρ < ((e m).1 + ρ • e0 p) 0 := by
              rw [add_smul_e0_zero]
              linarith
            let x : Wp := ⟨⟨(e m).1 + ρ • e0 p, h2⟩, h5⟩
            refine ⟨x, h1, ?_⟩
            have h6 : fold p ρ x.1.1 = (e m).1 := by
              rw [hfw]
              exact add_sub_cancel_right _ _
            show e.symm ⟨fold p ρ x.1.1, _⟩ = m
            rw [show (⟨fold p ρ x.1.1, hf0 x.1⟩ : EuclideanHalfSpace (p+1)) = e m from
              Subtype.ext h6]
            exact e.left_inv hm
        rw [himg]
        exact e.isOpen_inter_preimage (hT.preimage continuous_subtype_val)
    have b2 : Function.Bijective (pm (R := R) Ap {z}ᶜ (g.comp (incl Wp)) hm2 (p+1)) :=
      emb_bij (R := R) (g.comp (incl Wp)) hemb {z} isClosed_singleton
        (singleton_subset_iff.mpr ⟨⟨w, hwp⟩, hgw⟩) Ap hAp hm2 (p+1)
    have key : (pm (R := R) Ap {z}ᶜ (g.comp (incl Wp)) hm2 (p+1) : _ → _) =
        (pm (R := R) Aq {z}ᶜ g hgm (p+1)) ∘ (pm (R := R) Ap Aq (incl Wp) hm1 (p+1)) := by
      funext x
      rw [Function.comp_apply, pm_comp]
    rw [key] at b2
    exact (Function.Bijective.of_comp_iff _ b1).mp b2
  refine ⟨L, U, hUL, kl R p N L.1 a b, hq0U, hUi, hUV, hconn,
    fun q' hq' => gen_everywhere R p (pre p U) hconn _ q1 hq1U hgenq q' hq', fun hm => ?_⟩
  -- every class at `q0` is a multiple of the local one
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = resS R p N Lc.1 L.1 hLc' hc0 := ⟨_, rfl⟩
  obtain ⟨a2, b2, hc2, e2⟩ := kl_surj R p N L.1 h2
  have eu : u = kl R p N {q0} a2 b2 := by
    rw [← resS_kl R p N L.1 {q0} hm hc2, e2, hh2, resS_resS]
    exact ec.symm
  let K : Set ↥N := (Subtype.val : ↥N → M) ⁻¹' L.1
  have hKcl : IsClosed K := L.2.isClosed.preimage continuous_subtype_val
  let N0 : Set ↥N := Subtype.val ⁻¹' (e.source ∩ e ⁻¹' (Subtype.val ⁻¹' ball c (3 * ρ)))
  have hN0 : IsOpen N0 := (e.isOpen_inter_preimage
    (isOpen_ball.preimage continuous_subtype_val)).preimage continuous_subtype_val
  have hN0m : ∀ n : N0, n.1.1 ∈ e.source ∧ ‖(e n.1.1).1 - c‖ < 3 * ρ := fun n =>
    ⟨n.2.1, mem_ball_iff_norm.mp n.2.2⟩
  have hKN0 : K ⊆ range (incl N0) := fun n hn => by
    have h := (memL _).mp hn
    refine ⟨⟨n, h.1, ?_⟩, rfl⟩
    show (e n.1).1 ∈ ball c (3 * ρ)
    rw [mem_ball_iff_norm]
    linarith [h.2]
  let A' : Set N0 := incl N0 ⁻¹' Kᶜ
  have hmA : MapsTo (incl N0) A' Kᶜ := fun _ h => h
  have hexN := emb_bij (R := R) (incl N0) hN0.isOpenEmbedding_subtypeVal K hKcl hKN0 A' rfl hmA p
  obtain ⟨v, hv⟩ := hexN.surjective (cl R Kᶜ p a2)
  obtain ⟨a3, ha3, rfl⟩ := cl_surj A' p v
  have h5 := pm_cl (R := R) (incl N0) hmA ha3
  have h6 : cl R Kᶜ p (push R p (incl N0) a3) = cl R Kᶜ p a2 := h5.2.symm.trans hv
  obtain ⟨α, hα⟩ : ∃ α, a2 - push R p (incl N0) a3 - bd R p α ∈ supp R Kᶜ p := by
    have hr : PRel R Kᶜ p (a2 + (-1 : R) • push R p (incl N0) a3) :=
      rel_add hc2.1 (rel_smul _ h5.1)
    have h0 : cl R Kᶜ p (a2 + (-1 : R) • push R p (incl N0) a3) = 0 := by
      rw [cl_add hc2.1 (rel_smul _ h5.1), cl_smul _ h5.1, h6, neg_one_smul, add_neg_cancel]
    obtain ⟨α, hα⟩ := (cl_eq_zero_iff hr).mp h0
    rw [neg_one_smul, ← sub_eq_add_neg] at hα
    exact ⟨α, hα⟩
  have hn0 : ∀ n : N0, (e n.1.1).1 0 = 0 := fun n =>
    ImplicitAtlas.Full.XP.ReliefStalks.chart_coord_zero_of_not_interior e he (hN0m n).1 (hN n.1.2)
  have hσf : ∀ n : N0, fold p ρ ((e n.1.1).1 + (ρ / 2) • e0 p) = (e n.1.1).1 := by
    intro n
    unfold fold
    rw [add_smul_e0_zero, hn0, zero_add, min_eq_left (by linarith : ρ / 2 ≤ ρ)]
    abel
  have hσW : ∀ n : N0, (e n.1.1).1 + (ρ / 2) • e0 p ∈ Wset p c ρ := fun n => by
    show ‖fold p ρ ((e n.1.1).1 + (ρ / 2) • e0 p) - c‖ < 3 * ρ
    rw [hσf]
    exact (hN0m n).2
  have hσ1 : ∀ n : N0, (e n.1.1).1 + (ρ / 2) • e0 p ∈ V1set p c ρ := fun n => by
    refine ⟨hσW n, ?_⟩
    show ((e n.1.1).1 + (ρ / 2) • e0 p) 0 < ρ
    rw [add_smul_e0_zero, hn0]
    linarith
  have hec : Continuous (fun n : N0 => (e n.1.1).1) := continuous_subtype_val.comp
    (e.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun n => (hN0m n).1))
  let σ : C(N0, A1) := ⟨fun n => ⟨⟨_, hσW n⟩, hσ1 n⟩,
    ((hec.add continuous_const).subtype_mk _).subtype_mk _⟩
  have hgσ : gN.comp σ = incl N0 := by
    ext n : 1
    apply Subtype.ext
    show e.symm ⟨fold p ρ ((e n.1.1).1 + (ρ / 2) • e0 p), _⟩ = n.1.1
    rw [show (⟨fold p ρ ((e n.1.1).1 + (ρ / 2) • e0 p), hf0 ⟨_, hσW n⟩⟩ :
      EuclideanHalfSpace (p+1)) = e n.1.1 from Subtype.ext (hσf n)]
    exact e.left_inv (hN0m n).1
  let ι1 : C(A1, Eu p) := (incl (Wset p c ρ)).comp (incl A1)
  have hι1 : Function.Injective ι1 := fun x y h => Subtype.ext (Subtype.ext h)
  have lift1 : ∀ (k : ℕ) (s : singularChain R (Eu p) k), s ∈ supp R (V1set p c ρ) k →
      ∃ sv : singularChain R A1 k, push R k ι1 sv = s := by
    intro k s hs
    obtain ⟨sw, hsw⟩ := supp_le_range R _ _ (supp_mono hV1W _ hs)
    have h : sw ∈ supp R A1 k := supp_reflect R _ _ k sw (by rw [hsw]; exact hs)
    obtain ⟨sv, hsv⟩ := supp_le_range R A1 k h
    refine ⟨sv, ?_⟩
    rw [← hsw, ← hsv, ← push_comp]
  obtain ⟨y, hy⟩ : ∃ y, y = push R p (ι1.comp σ) a3 := ⟨_, rfl⟩
  have hyV1 : y ∈ supp R (V1set p c ρ) p := hy ▸
    push_supp (ι1.comp σ) (A := univ) (B := V1set p c ρ) (fun n _ => hσ1 n) (mem_supp_univ R _ _)
  have hyrel : PRel R (V2set p c ρ) p y := by
    rw [hy]
    refine (pm_cl (R := R) (ι1.comp σ) (B := V2set p c ρ) (fun n hn => ?_) ha3).1
    show 2 * ρ < ‖fold p ρ ((e n.1.1).1 + (ρ / 2) • e0 p) - c‖ ∧
      ‖fold p ρ ((e n.1.1).1 + (ρ / 2) • e0 p) - c‖ < 3 * ρ
    rw [hσf]
    refine ⟨?_, (hN0m n).2⟩
    by_contra h
    push_neg at h
    exact hn ((memL _).mpr ⟨(hN0m n).1, h⟩)
  obtain ⟨t, s1, hs1, d, hd, hyd⟩ := hsplit y hyV1 hyrel
  obtain ⟨s1v, hs1v⟩ := lift1 (p+1) s1 hs1
  obtain ⟨dv, hdv⟩ := lift1 p d (supp_mono inter_subset_left _ hd)
  have hdvK : push R p gN dv ∈ supp R Kᶜ p := by
    have h1 : push R p (incl A1) dv ∈ supp R A2 p := by
      refine supp_reflect R _ _ p _ ?_
      rw [← push_comp]
      show push R p ι1 dv ∈ _
      rw [hdv]
      exact supp_mono inter_subset_right _ hd
    exact push_supp gN hNL (supp_reflect R A1 A2 p dv h1)
  have hz1ι : push R p ι1 z1v = z1 := by
    rw [← hz1w, ← hz1v, ← push_comp]
  have hσa : push R p σ a3 = t • z1v + bd R p s1v + dv := by
    apply push_inj ι1 hι1
    rw [map_add, map_add, map_smul, ← push_bd, hs1v, hdv, hz1ι, ← push_comp, ← hy]
    exact hyd
  have hia : push R p (incl N0) a3 =
      -(t • a) + bd R p (push R (p+1) gN s1v) + push R p gN dv := by
    rw [← hgσ, push_comp, hσa, map_add, map_add, map_smul, ← push_bd]
    rw [ha, smul_neg, neg_neg]
  obtain ⟨α', hα'⟩ : ∃ α', α' = α + push R (p+1) gN s1v := ⟨_, rfl⟩
  have hv' : a2 + t • a - bd R p α' ∈ supp R Kᶜ p := by
    have h : a2 + t • a - bd R p α' =
        (a2 - push R p (incl N0) a3 - bd R p α) + push R p gN dv := by
      rw [hia, hα', map_add]
      abel
    rw [h]
    exact add_mem hα hdvK
  have hc1 := cond_mono R p N L.1 {q0} hm hcond
  have hc3 := cond_mono R p N L.1 {q0} hm hc2
  have hcs := cond_add R p N {q0} hc3 (cond_smul R p N {q0} t hc1)
  have hsum : kl R p N {q0} (a2 + t • a) (b2 + t • b) = 0 := by
    have hqK : K ⊇ (Subtype.val : ↥N → M) ⁻¹' {q0} := preimage_mono hm
    have hβ2 : PRel R {q0}ᶜ (p+1) (b2 + t • b + push R (p+1) (valN N) α') := by
      rw [rel_succ]
      rw [bd_sum3 R p (valN N) t a2 a b2 b α']
      have hL : (L.1ᶜ : Set M) ⊆ {q0}ᶜ := compl_subset_compl.mpr hm
      refine sub_mem (add_mem (supp_mono hL _ hc2.2)
        (Submodule.smul_mem _ _ (supp_mono hL _ hcond.2))) ?_
      exact push_supp (valN N) (A := Kᶜ) (B := {q0}ᶜ) (fun n hn h => hn (hqK h)) hv'
    have h0 : cl R {q0}ᶜ (p+1) (b2 + t • b + push R (p+1) (valN N) α') = 0 :=
      (ImplicitAtlas.Full.XP.ReliefStalks.boundary_pointH_vanish (R := R) hint (p+1)).elim _ _
    obtain ⟨γ, hγ⟩ := (cl_eq_zero_iff hβ2).mp h0
    refine (kl_eq_zero_iff R p N {q0} hcs).mpr ⟨α', -γ, ?_, ?_⟩
    · exact supp_mono (compl_subset_compl.mpr hqK) _ hv'
    · rw [map_neg, ← sub_eq_add_neg]
      exact hγ
  refine ⟨-t, ?_⟩
  rw [resS_kl R p N L.1 {q0} hm hcond, neg_smul]
  have h := kl_add R p N {q0} hc3 (cond_smul R p N {q0} t hc1)
  rw [hsum, kl_smul R p N {q0} t hc1, ← eu] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem local_gen (hNt : IsTameBoundarySubmanifold (p+1) M N) (q0 : M)
    (hq0 : q0 ∈ interiorUnion (p+1) M N) (V : Opens M) (hV : q0 ∈ V) (u : H0 R p N {q0}) :
    LocalGen R p N hNt.1 q0 V u := by
  by_cases hint : q0 ∈ interiorPoints (p+1) M
  · exact localGen_int R p N hNt.2.1 hNt.1 q0 hint V hV u
  · exact localGen_bdry R p N hNt q0 hint (hq0.resolve_left hint) V hV u

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

end
