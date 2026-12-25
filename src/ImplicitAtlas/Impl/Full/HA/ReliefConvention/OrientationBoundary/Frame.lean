import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Cone
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Simplex
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Sheaf

/-!
# The relative fundamental cycle of a boundary chart
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.PointHomology ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.XP.ReliefStalks

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

/-! ### Facets avoid interior points of the simplex -/

theorem coord_face_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (b : AffineBasis (Fin (N+1)) ℝ E) [FiniteDimensional ℝ E] (i : Fin (N+1))
    (f : Fin (k+1) → Fin (N+1)) (hf : ∀ l, f l ≠ i) (u : Pt k) :
    b.coord i (affE (fun l => b (f l)) u) = 0 := by
  rw [coord_affE]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  rw [b.coord_apply_ne (hf l).symm, mul_zero]

theorem face_avoid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (b : AffineBasis (Fin (k+2)) ℝ E) (y : E) (hy : ∀ i, 0 < b.coord i y)
    (i : Fin (k+2)) (u : Pt k) : affE b (coface k i u) ≠ y := by
  intro h
  have e : affE b (coface k i u) = affE (fun j => b (i.succAbove j)) u :=
    DFunLike.congr_fun (affE_comp_coface b i) u
  have h0 := face_coord b i u
  rw [← e, h] at h0
  exact (hy i).ne' h0

theorem symm_openEmb {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : PartialHomeomorph X Y) : IsOpenEmbedding (fun w : e.target => e.symm w.1) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (e.continuousOn_symm.comp_continuous continuous_subtype_val (fun w => w.2)) ?_ ?_
  · intro a b h
    have := congrArg e h
    rw [e.right_inv a.2, e.right_inv b.2] at this
    exact Subtype.ext this
  · intro s hs
    have hs' : IsOpen (Subtype.val '' s) := e.open_target.isOpenMap_subtype_val s hs
    have : (fun w : e.target => e.symm w.1) '' s = e.source ∩ e ⁻¹' (Subtype.val '' s) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨e.map_target w.2, w, hw, ?_⟩
        exact (e.right_inv w.2).symm
      · rintro ⟨hz, w, hw, hwz⟩
        refine ⟨w, hw, ?_⟩
        show e.symm w.1 = z
        rw [hwz, e.left_inv hz]
    rw [this]
    exact e.isOpen_inter_preimage hs'

/-! ### Charts at boundary points -/

variable (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m+1)) M]

/-- The regrading index of the two columns. -/
abbrev mm : ℤ := ((m+1 : ℕ) : ℤ) - 1

structure Frame (x : M) where
  e : PartialHomeomorph M (EuclideanHalfSpace (m+1))
  he : e ∈ atlas (EuclideanHalfSpace (m+1)) M
  hx : x ∈ e.source
  p : Eu (m+1)
  hpx : (e x).1 = p
  hp : p 0 = 0
  t : ℝ
  ht : 0 < t
  htgt : ∀ y : EuclideanHalfSpace (m+1), dist y.1 p ≤ 2 * t → y ∈ e.target

theorem frame_exists (x : M) (hx : x ∈ boundaryPoints (m+1) M) (U : Set M) (hU : IsOpen U)
    (hxU : x ∈ U) : ∃ F : Frame m M x, ∀ y : EuclideanHalfSpace (m+1),
      dist y.1 F.p ≤ 2 * F.t → F.e.symm y ∈ U := by
  have hx0 : x ∈ (chartAt (EuclideanHalfSpace (m+1)) x).source := mem_chart_source _ x
  have hW : IsOpen ((chartAt (EuclideanHalfSpace (m+1)) x).target ∩
      (chartAt (EuclideanHalfSpace (m+1)) x).symm ⁻¹' U) :=
    (chartAt (EuclideanHalfSpace (m+1)) x).isOpen_inter_preimage_symm hU
  have hxW : (chartAt (EuclideanHalfSpace (m+1)) x) x ∈
      (chartAt (EuclideanHalfSpace (m+1)) x).target ∩
      (chartAt (EuclideanHalfSpace (m+1)) x).symm ⁻¹' U := by
    refine ⟨(chartAt (EuclideanHalfSpace (m+1)) x).map_source hx0, ?_⟩
    rw [mem_preimage, (chartAt (EuclideanHalfSpace (m+1)) x).left_inv hx0]
    exact hxU
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hpO : ((chartAt (EuclideanHalfSpace (m+1)) x) x).1 ∈ O := by
    have h := hxW
    rw [← hOW] at h
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hpO
  have hp : (chartAt (EuclideanHalfSpace (m+1)) x x).1 0 = 0 := by
    have h := interiorPoints_iff_chart (chartAt (EuclideanHalfSpace (m+1)) x)
      (chart_mem_atlas _ x) hx0
    have h0 : 0 ≤ (chartAt (EuclideanHalfSpace (m+1)) x x).1 0 :=
      (chartAt (EuclideanHalfSpace (m+1)) x x).2
    exact le_antisymm (not_lt.mp fun hc => hx (h.2 hc)) h0
  have key : ∀ y : EuclideanHalfSpace (m+1),
      dist y.1 (chartAt (EuclideanHalfSpace (m+1)) x x).1 ≤ 2 * (ε/4) →
      y ∈ (chartAt (EuclideanHalfSpace (m+1)) x).target ∩
        (chartAt (EuclideanHalfSpace (m+1)) x).symm ⁻¹' U := by
    intro y hy
    rw [← hOW]
    refine hball ?_
    rw [Metric.mem_ball]
    show dist y.1 (chartAt (EuclideanHalfSpace (m+1)) x x).1 < ε
    linarith
  exact ⟨⟨chartAt (EuclideanHalfSpace (m+1)) x, chart_mem_atlas _ x, hx0,
    (chartAt (EuclideanHalfSpace (m+1)) x x).1, rfl, hp, ε/4, by positivity,
    fun y hy => (key y hy).1⟩, fun y hy => (key y hy).2⟩

namespace Frame

variable {m M} {x : M} (F : Frame m M x)

theorem upper (u : Pt (m+1)) : 0 ≤ (affE (B F.p F.t F.ht) u) 0 :=
  simplex_upper F.p F.t F.ht F.hp _ (simplex_coord_nonneg _ u _)

def lift (u : Pt (m+1)) : EuclideanHalfSpace (m+1) := ⟨affE (B F.p F.t F.ht) u, F.upper u⟩

theorem lift_mem (u : Pt (m+1)) : F.lift u ∈ F.e.target :=
  F.htgt _ (simplex_near F.p F.t F.ht _ (fun i => simplex_coord_nonneg _ u i))

theorem lift_cont : Continuous F.lift := (affE (B F.p F.t F.ht)).continuous.subtype_mk _

/-- The singular simplex of the chart. -/
def sig : C(Pt (m+1), M) :=
  ⟨fun u => F.e.symm (F.lift u),
    F.e.continuousOn_symm.comp_continuous F.lift_cont F.lift_mem⟩

theorem sig_source (u : Pt (m+1)) : F.sig u ∈ F.e.source := F.e.map_target (F.lift_mem u)

theorem e_sig (u : Pt (m+1)) : F.e (F.sig u) = F.lift u := F.e.right_inv (F.lift_mem u)

theorem face_z0 (u : Pt m) : (F.lift (coface m (apex m) u)).1 0 = 0 := by
  have e : affE (B F.p F.t F.ht) (coface m (apex m) u) =
      affE (fun j => B F.p F.t F.ht ((apex m).succAbove j)) u :=
    DFunLike.congr_fun (affE_comp_coface (B F.p F.t F.ht) (apex m)) u
  have h := face_coord (B F.p F.t F.ht) (apex m) u
  rw [← e, coord_apex F.p F.t F.ht F.hp] at h
  exact (div_eq_zero_iff.1 h).resolve_right F.ht.ne'

theorem face_mem (u : Pt m) : F.sig (coface m (apex m) u) ∈ boundaryPoints (m+1) M := by
  intro hint
  have h := (interiorPoints_iff_chart F.e F.he (F.sig_source _)).1 hint
  rw [F.e_sig, F.face_z0] at h
  exact lt_irrefl _ h

/-- The boundary facet. -/
def sigB : C(Pt m, ↥(boundaryPoints (m+1) M)) :=
  ⟨fun u => ⟨F.sig (coface m (apex m) u), F.face_mem u⟩,
    (F.sig.continuous.comp (coface m (apex m)).continuous).subtype_mk _⟩

def Dh : Set (EuclideanHalfSpace (m+1)) := {y | y.1 ∈ D0 F.p F.t F.ht}

theorem Dh_sub : F.Dh ⊆ F.e.target := fun y hy =>
  F.htgt y (simplex_near F.p F.t F.ht _ (D0_nonneg F.p F.t F.ht _ hy))

theorem Dh_compact : IsCompact F.Dh := by
  have hc : IsClosed {v : Eu (m+1) | 0 ≤ v 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin (m+1))).continuous
  exact (hc.isClosedEmbedding_subtypeVal.isCompact_preimage (D0_compact F.p F.t F.ht) : _)

/-- The compact neighbourhood of `x`. -/
def D : KSet M := ⟨F.e.symm '' F.Dh,
  F.Dh_compact.image_of_continuousOn (F.e.continuousOn_symm.mono F.Dh_sub)⟩

theorem mem_D {z : M} : z ∈ F.D.1 ↔ z ∈ F.e.source ∧ (F.e z).1 ∈ D0 F.p F.t F.ht := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyt := F.Dh_sub hy
    refine ⟨F.e.map_target hyt, ?_⟩
    rw [F.e.right_inv hyt]
    exact hy
  · rintro ⟨hz, h⟩
    exact ⟨F.e z, h, F.e.left_inv hz⟩

theorem x_mem : x ∈ F.D.1 := F.mem_D.2 ⟨F.hx, by rw [F.hpx]; exact centre_mem F.p F.t F.ht F.hp⟩

/-- A point of the simplex with vanishing `i`-th coordinate, `i` not the apex, misses `D`. -/
theorem not_mem_D (u : Pt (m+1)) (i : Fin (m+2)) (hi : i ≠ apex m)
    (h0 : (B F.p F.t F.ht).coord i (affE (B F.p F.t F.ht) u) = 0) : F.sig u ∉ F.D.1 := by
  intro h
  have h1 := (F.mem_D.1 h).2
  rw [F.e_sig] at h1
  exact (D0_pos F.p F.t F.ht _ h1 i hi).ne' h0

theorem face_not_mem (i : Fin (m+2)) (hi : i ≠ apex m) (u : Pt m) :
    F.sig (coface m i u) ∉ F.D.1 := by
  refine F.not_mem_D _ i hi ?_
  have e : affE (B F.p F.t F.ht) (coface m i u) =
      affE (fun j => B F.p F.t F.ht (i.succAbove j)) u :=
    DFunLike.congr_fun (affE_comp_coface (B F.p F.t F.ht) i) u
  rw [e]
  exact face_coord _ i u

/-! ### The open neighbourhood with connected interior -/

def Vx : Opens M :=
  ⟨F.e.source ∩ F.e ⁻¹' (Subtype.val ⁻¹' W0 F.p F.t F.ht),
    F.e.isOpen_inter_preimage
      ((W0_open F.p F.t F.ht).preimage continuous_subtype_val)⟩

theorem x_mem_Vx : x ∈ F.Vx :=
  ⟨F.hx, show (F.e x).1 ∈ W0 F.p F.t F.ht by rw [F.hpx]; exact centre_W0 F.p F.t F.ht F.hp⟩

theorem Vx_sub_D : (F.Vx : Set M) ⊆ F.D.1 := by
  rintro z ⟨hz, hW⟩
  refine F.mem_D.2 ⟨hz, W0_sub F.p F.t F.ht _ hW ?_⟩
  rw [coord_apex F.p F.t F.ht F.hp]
  exact div_nonneg (F.e z).2 F.ht.le

theorem C0_lift (v : Eu (m+1)) (hv : v ∈ C0 F.p F.t F.ht) :
    ∃ h : 0 ≤ v 0, (⟨v, h⟩ : EuclideanHalfSpace (m+1)) ∈ F.e.target ∧ 0 < v 0 := by
  have h1 : 0 < v 0 := by
    have h := hv.2
    rw [mem_setOf_eq, coord_apex F.p F.t F.ht F.hp] at h
    exact (div_pos_iff_of_pos_right F.ht).1 h
  have hD : v ∈ D0 F.p F.t F.ht := W0_sub F.p F.t F.ht v hv.1 (le_of_lt hv.2)
  exact ⟨h1.le, F.Dh_sub (show (⟨v, h1.le⟩ : EuclideanHalfSpace (m+1)) ∈ F.Dh from hD), h1⟩

/-- The interior part of `Vx` is connected. -/
theorem Vx_int_preconnected :
    IsPreconnected ((Subtype.val : ↥(interiorPoints (m+1) M) → M) ⁻¹' (F.Vx : Set M)) := by
  let h : C0 F.p F.t F.ht → ↥(interiorPoints (m+1) M) := fun v =>
    ⟨F.e.symm ⟨v.1, (F.C0_lift v.1 v.2).choose⟩, by
      have hT := (F.C0_lift v.1 v.2).choose_spec.1
      refine (interiorPoints_iff_chart F.e F.he (F.e.map_target hT)).2 ?_
      rw [F.e.right_inv hT]
      exact (F.C0_lift v.1 v.2).choose_spec.2⟩
  have hc : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    exact F.e.continuousOn_symm.comp_continuous (continuous_subtype_val.subtype_mk _)
      (fun v => (F.C0_lift v.1 v.2).choose_spec.1)
  have hr : Set.range h =
      (Subtype.val : ↥(interiorPoints (m+1) M) → M) ⁻¹' (F.Vx : Set M) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      have hT := (F.C0_lift v.1 v.2).choose_spec.1
      refine ⟨F.e.map_target hT, ?_⟩
      show (F.e (F.e.symm _)).1 ∈ W0 F.p F.t F.ht
      rw [F.e.right_inv hT]
      exact v.2.1
    · rintro ⟨hz, hW⟩
      have h0 : 0 < (F.e z.1).1 0 := (interiorPoints_iff_chart F.e F.he hz).1 z.2
      have hv : (F.e z.1).1 ∈ C0 F.p F.t F.ht := by
        refine ⟨hW, ?_⟩
        rw [mem_setOf_eq, coord_apex F.p F.t F.ht F.hp]
        exact div_pos h0 F.ht
      refine ⟨⟨_, hv⟩, Subtype.ext ?_⟩
      exact F.e.left_inv hz
  have : PreconnectedSpace (C0 F.p F.t F.ht) :=
    Subtype.preconnectedSpace (C0_convex F.p F.t F.ht).isPreconnected
  rw [← hr]
  exact isPreconnected_range hc

theorem Vx_int_nonempty : ∃ z ∈ F.Vx, z ∈ interiorPoints (m+1) M := by
  obtain ⟨v, hv⟩ := C0_nonempty F.p F.t F.ht
  obtain ⟨h, hT, h0⟩ := F.C0_lift v hv
  refine ⟨F.e.symm ⟨v, h⟩, ⟨F.e.map_target hT, ?_⟩, ?_⟩
  · show (F.e (F.e.symm _)).1 ∈ W0 F.p F.t F.ht
    rw [F.e.right_inv hT]
    exact hv.1
  · refine (interiorPoints_iff_chart F.e F.he (F.e.map_target hT)).2 ?_
    rw [F.e.right_inv hT]
    exact h0

/-- Every neighbourhood of `x` contains interior points of `Vx`. -/
theorem int_near (N : Set M) (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ z ∈ N, z ∈ F.Vx ∧ z ∈ interiorPoints (m+1) M := by
  have hW : IsOpen (F.e.target ∩ F.e.symm ⁻¹' (N ∩ F.Vx)) :=
    F.e.isOpen_inter_preimage_symm (hN.inter F.Vx.2)
  have hxW : F.e x ∈ F.e.target ∩ F.e.symm ⁻¹' (N ∩ F.Vx) := by
    refine ⟨F.e.map_source F.hx, ?_⟩
    rw [mem_preimage, F.e.left_inv F.hx]
    exact ⟨hxN, F.x_mem_Vx⟩
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  have hpO : (F.e x).1 ∈ O := by
    have h := hxW
    rw [← hOW] at h
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ hpO
  let v : Eu (m+1) := F.p + (ε/2) • EuclideanSpace.single (0 : Fin (m+1)) (1:ℝ)
  have hv0 : v 0 = ε/2 := by
    show F.p 0 + (ε/2) • (EuclideanSpace.single (0 : Fin (m+1)) (1:ℝ)) 0 = ε/2
    rw [F.hp, EuclideanSpace.single_apply, if_pos rfl, zero_add, smul_eq_mul, mul_one]
  have hv : (⟨v, by rw [hv0]; positivity⟩ : EuclideanHalfSpace (m+1)) ∈
      F.e.target ∩ F.e.symm ⁻¹' (N ∩ F.Vx) := by
    rw [← hOW]
    refine hball ?_
    rw [Metric.mem_ball]
    show dist v (F.e x).1 < ε
    rw [F.hpx, dist_eq_norm, add_sub_cancel_left, norm_smul, EuclideanSpace.norm_single,
      norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  refine ⟨_, hv.2.1, hv.2.2, ?_⟩
  refine (interiorPoints_iff_chart F.e F.he (F.e.map_target hv.1)).2 ?_
  rw [F.e.right_inv hv.1]
  show 0 < v 0
  rw [hv0]
  positivity

/-! ### The chains -/

variable (R : Type) [CommRing R]

def bM : singularChain R M (m+1) := single R F.sig 1

def aM : singularChain R ↥(boundaryPoints (m+1) M) m := single R F.sigB 1

theorem push_aM : push R m (boundaryInclusion (m+1) M) (F.aM R) =
    single R (F.sig.comp (coface m (apex m))) 1 := by
  rw [aM, push_single]
  rfl

/-- `∂b + ι a` is supported away from `D`. -/
theorem bd_add_supp :
    push R m (boundaryInclusion (m+1) M) (F.aM R) + bd R m (F.bM R) ∈ supp R (F.D.1ᶜ) m := by
  have key : push R m (boundaryInclusion (m+1) M) (F.aM R) + bd R m (F.bM R) =
      ∑ i ∈ Finset.univ.erase (apex m),
        ((-1 : R)^(i : ℕ)) • single R (F.sig.comp (coface m i)) 1 := by
    rw [F.push_aM, bM, bd_single, ← Finset.add_sum_erase _ _ (Finset.mem_univ (apex m))]
    have h1 : ((apex m : Fin (m+2)) : ℕ) = 1 := rfl
    rw [h1, pow_one, neg_one_smul, add_neg_cancel_left]
  rw [key]
  refine Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1))
  rintro _ ⟨u, rfl⟩
  exact F.face_not_mem i (Finset.ne_of_mem_erase hi) u

/-- The set of pairs for the boundary column. -/
abbrev SA (K : KSet M) : Set ↥(boundaryPoints (m+1) M) :=
  ((Subtype.val : ↥(boundaryPoints (m+1) M) → M) ⁻¹' K.1)ᶜ

theorem rel_aM_D : Rel R (SA (m := m) F.D) m (F.aM R) := by
  cases m with
  | zero => exact rel_zero _ _
  | succ k =>
    rw [rel_succ, aM, bd_single]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1))
    rintro _ ⟨u, rfl⟩
    show F.sig (coface (k+1) (apex (k+1)) (coface k j u)) ∉ F.D.1
    refine F.not_mem_D _ ((apex (k+1)).succAbove j) (Fin.succAbove_ne _ _) ?_
    have e1 : affE (B F.p F.t F.ht) (coface (k+1) (apex (k+1)) (coface k j u)) =
        affE (fun l => B F.p F.t F.ht ((apex (k+1)).succAbove l)) (coface k j u) :=
      DFunLike.congr_fun (affE_comp_coface (B F.p F.t F.ht) (apex (k+1))) (coface k j u)
    have e2 : affE (fun l => B F.p F.t F.ht ((apex (k+1)).succAbove l)) (coface k j u) =
        affE (fun l => B F.p F.t F.ht ((apex (k+1)).succAbove (j.succAbove l))) u :=
      DFunLike.congr_fun (affE_comp_coface
        (fun l => B F.p F.t F.ht ((apex (k+1)).succAbove l)) j) u
    rw [e1, e2]
    refine coord_face_zero (B F.p F.t F.ht) _ _ (fun l h => ?_) u
    exact Fin.succAbove_ne j l (Fin.succAbove_right_injective h)

theorem rel_aM (K : KSet M) (hK : K.1 ⊆ F.D.1) : Rel R (SA (m := m) K) m (F.aM R) :=
  rel_mono (R := R) (compl_subset_compl.mpr (preimage_mono hK)) (F.rel_aM_D R)

theorem pr_bd_add (K : KSet M) (hK : K.1 ⊆ F.D.1) :
    pr R (K.1ᶜ : Set M) m
      (push R m (boundaryInclusion (m+1) M) (F.aM R) + bd R m (F.bM R)) = 0 := by
  have hsub : F.D.1ᶜ ⊆ K.1ᶜ := compl_subset_compl.mpr hK
  have h : supp R (F.D.1ᶜ) m ≤ supp R (K.1ᶜ) m :=
    ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono (R := R) hsub m
  exact (pr_eq_zero _ _ _).2 (h (F.bd_add_supp R))

/-! ### The cocycle -/

abbrev uK (K : KSet M) := (subspacePairArrow R (m+1) (boundaryPoints (m+1) M)).app K

theorem h0 : mm m - (m : ℤ) = 0 := by
  unfold mm
  push_cast
  ring

theorem h1 : mm m - ((m+1 : ℕ) : ℤ) = -1 := by
  unfold mm
  push_cast
  ring

def α0 (K : KSet M) :
    ((regradeFunctor R (mm m)).obj (singularPair R (SA (m := m) K))).X 0 :=
  rg (singularPair R (SA (m := m) K)) (mm m) 0 m h0 (pr R (SA (m := m) K) m (F.aM R))

def β0 (K : KSet M) : ((regradeFunctor R (mm m)).obj (singularPair R (K.1ᶜ))).X (-1) :=
  rg (singularPair R (K.1ᶜ)) (mm m) (-1) (m+1) h1 (pr R (K.1ᶜ) (m+1) (F.bM R))

theorem coc_d (K : KSet M) (hK : K.1 ⊆ F.D.1) :
    (shiftComplex (cone (uK (m := m) (M := M) R K)) (-1)).d 0 (0+1)
      (sh0 (uK (m := m) (M := M) R K) (F.α0 R K) (F.β0 R K)) = 0 := by
  have hA : ((supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).obj K).d 0 1
      (F.α0 R K) = 0 :=
    rg_d_rel (SA (m := m) K) (mm m) 0 m h0 1 (by norm_num) (F.aM R) (F.rel_aM R K hK)
  have hu : (uK (m := m) (M := M) R K).f 0 (F.α0 R K) =
      rg (singularPair R (K.1ᶜ)) (mm m) 0 m h0
        (pr R (K.1ᶜ) m (push R m (boundaryInclusion (m+1) M) (F.aM R))) := by
    refine (rg_map (singularPair R (SA (m := m) K)) (mm m) 0 m h0
      (C' := singularPair R (K.1ᶜ))
      (pairMap R (SA (m := m) K) (K.1ᶜ) (boundaryInclusion (m+1) M) (fun _ hy => hy)) _).trans ?_
    rw [pairMap_pr]
  have hB : ((supportPairK R (mm m) (ambientFamily M)).obj K).d (-1) 0 (F.β0 R K) =
      rg (singularPair R (K.1ᶜ)) (mm m) 0 m h0 (pr R (K.1ᶜ) m (bd R m (F.bM R))) := by
    refine (rg_d (singularPair R (K.1ᶜ)) (mm m) (-1) m 0 h1 h0 _).trans ?_
    rw [d_pr]
  have hsum : (uK (m := m) (M := M) R K).f 0 (F.α0 R K) +
      ((supportPairK R (mm m) (ambientFamily M)).obj K).d (-1) 0 (F.β0 R K) = 0 := by
    have h2 : rg (singularPair R (K.1ᶜ : Set M)) (mm m) 0 m h0
        (pr R (K.1ᶜ : Set M) m (push R m (boundaryInclusion (m+1) M) (F.aM R))) +
        rg (singularPair R (K.1ᶜ : Set M)) (mm m) 0 m h0
          (pr R (K.1ᶜ : Set M) m (bd R m (F.bM R))) = 0 := by
      rw [← map_add, ← map_add, F.pr_bd_add R K hK, map_zero]
    exact (congrArg₂ (fun a b => a + b) hu hB).trans h2
  exact (sh0_cocycle (uK (m := m) (M := M) R K) (F.α0 R K) (F.β0 R K)).2 ⟨hA, hsum⟩

/-- The class of the relative fundamental cycle on `K ⊆ D`. -/
def cl (K : KSet M) (hK : K.1 ⊆ F.D.1) : (orientationConeK R (m+1) M).obj K :=
  cls (shiftComplex (cone (uK (m := m) (M := M) R K)) (-1)) 0
    (sh0 (uK (m := m) (M := M) R K) (F.α0 R K) (F.β0 R K)) (F.coc_d R K hK)

theorem cl_res (K L : KSet M) (hK : K.1 ⊆ F.D.1) (h : L.1 ⊆ K.1) :
    ((orientationConeK R (m+1) M).res K L h).hom (F.cl R K hK) = F.cl R L (h.trans hK) := by
  have hα : ((supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).res K L h).f 0
      (F.α0 R K) = F.α0 R L := by
    refine (rg_map (singularPair R (SA (m := m) K)) (mm m) 0 m h0
      (C' := singularPair R (SA (m := m) L))
      (pairMap R (SA (m := m) K) (SA (m := m) L) (ContinuousMap.id _)
        (fun _ hy hyL => hy (h hyL))) _).trans ?_
    rw [pairMap_pr, push_id]
    rfl
  have hβ : ((supportPairK R (mm m) (ambientFamily M)).res K L h).f (-1) (F.β0 R K) =
      F.β0 R L := by
    refine (rg_map (singularPair R (K.1ᶜ)) (mm m) (-1) (m+1) h1
      (C' := singularPair R (L.1ᶜ))
      (pairMap R (K.1ᶜ) (L.1ᶜ) (ContinuousMap.id M) (fun _ hy hyL => hy (h hyL))) _).trans ?_
    rw [pairMap_pr, push_id]
    rfl
  have hφ : ((boundaryReliefComplex R (m+1) M).res K L h).f 0
      (sh0 (uK (m := m) (M := M) R K) (F.α0 R K) (F.β0 R K)) =
      sh0 (uK (m := m) (M := M) R L) (F.α0 R L) (F.β0 R L) := by
    show sh0 (uK (m := m) (M := M) R L)
        (((supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).res K L h).f 0
          (F.α0 R K))
        (((supportPairK R (mm m) (ambientFamily M)).res K L h).f (-1) (F.β0 R K)) = _
    rw [hα, hβ]
  have hcl : ((boundaryReliefComplex R (m+1) M).obj L).d 0 (0+1)
      (((boundaryReliefComplex R (m+1) M).res K L h).f 0
        (sh0 (uK (m := m) (M := M) R K) (F.α0 R K) (F.β0 R K))) = 0 := by
    rw [hφ]
    exact F.coc_d R L (h.trans hK)
  refine (cls_map ((boundaryReliefComplex R (m+1) M).res K L h) 0 _ (F.coc_d R K hK) hcl).trans ?_
  exact cls_congr _ 0 _ _ hφ

/-! ### Stalks of the columns -/

theorem gen_int (z : M) (hz : z ∈ F.D.1) (hzi : z ∉ boundaryPoints (m+1) M) :
    Rel R ({z}ᶜ : Set M) (m+1) (F.bM R) ∧
      Function.Bijective (fun r : R => r • ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R
        ({z}ᶜ : Set M) (m+1) (F.bM R)) := by
  obtain ⟨hzs, hzD⟩ := F.mem_D.1 hz
  have hint : z ∈ interiorPoints (m+1) M := by
    by_contra h
    exact hzi h
  have hz0 : 0 < (F.e z).1 0 := (interiorPoints_iff_chart F.e F.he hzs).1 hint
  have hy : F.e z ∈ F.e.target := F.e.map_source hzs
  let yT : F.e.target := ⟨F.e z, hy⟩
  have hcoord : ∀ i, 0 < (B F.p F.t F.ht).coord i (F.e z).1 := fun i =>
    D0_interior_pos F.p F.t F.ht F.hp _ hzD hz0 i
  let σT : C(Pt (m+1), F.e.target) :=
    ⟨fun u => ⟨F.lift u, F.lift_mem u⟩, F.lift_cont.subtype_mk _⟩
  let g : C(F.e.target, M) := ⟨fun w => F.e.symm w.1, (symm_openEmb F.e).continuous⟩
  let ι : C(F.e.target, Eu (m+1)) :=
    ⟨fun w => w.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  have hgy : g yT = z := F.e.left_inv hzs
  have hgσ : push R (m+1) g (single R σT 1) = F.bM R := by
    rw [push_single]
    rfl
  have hισ : push R (m+1) ι (single R σT 1) = single R (affE (B F.p F.t F.ht)) 1 := by
    rw [push_single]
    rfl
  have hrel : Rel R ({yT}ᶜ : Set F.e.target) (m+1) (single R σT 1) := by
    rw [rel_succ, bd_single]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1))
    rintro _ ⟨u, rfl⟩ h
    exact face_avoid (B F.p F.t F.ht) _ hcoord i u (congrArg (fun w : F.e.target => w.1.1) h)
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp F.e.open_target
  let V : Set (Eu (m+1)) := O ∩ {v | 0 < v 0}
  have hV : IsOpen V :=
    hO.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m+1))).continuous)
  have hVT : ∀ v : V, (⟨v.1, le_of_lt v.2.2⟩ : EuclideanHalfSpace (m+1)) ∈ F.e.target := by
    intro v
    rw [← hOe]
    exact v.2.1
  have hyO : (F.e z).1 ∈ O := by
    have h : F.e z ∈ Subtype.val ⁻¹' O := by
      rw [hOe]
      exact hy
    exact h
  let f2 : C(V, Eu (m+1)) := ⟨Subtype.val, continuous_subtype_val⟩
  let f1 : C(V, F.e.target) := ⟨fun v => ⟨⟨v.1, le_of_lt v.2.2⟩, hVT v⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have hf2 : IsOpenEmbedding f2 := hV.isOpenEmbedding_subtypeVal
  have hf1e : IsEmbedding f1 :=
    IsEmbedding.of_comp f1.continuous ι.continuous hf2.isEmbedding
  have hf1r : Set.range f1 = {w : F.e.target | 0 < w.1.1 0} := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact v.2.2
    · intro hw
      have hwO : w.1.1 ∈ O := by
        have h : w.1 ∈ Subtype.val ⁻¹' O := by
          rw [hOe]
          exact w.2
        exact h
      exact ⟨⟨w.1.1, hwO, hw⟩, rfl⟩
  have hf1 : IsOpenEmbedding f1 := by
    refine ⟨hf1e, ?_⟩
    rw [hf1r]
    exact isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin (m+1))).continuous.comp ι.continuous)
  have hm1 : Set.MapsTo f1 (f1 ⁻¹' {yT}ᶜ) ({yT}ᶜ) := fun v hv => hv
  have hA2 : f1 ⁻¹' {yT}ᶜ = f2 ⁻¹' {(F.e z).1}ᶜ := by
    ext v
    refine not_congr ?_
    constructor
    · intro h
      exact congrArg (fun w : F.e.target => w.1.1) h
    · intro h
      exact Subtype.ext (Subtype.ext h)
  have hm2 : Set.MapsTo f2 (f1 ⁻¹' {yT}ᶜ) ({(F.e z).1}ᶜ) := fun v hv => by
    rw [hA2] at hv
    exact hv
  have b1 := emb_bij (R := R) f1 hf1 {yT} isClosed_singleton
    (by
      rw [hf1r, singleton_subset_iff]
      exact hz0) _ rfl hm1 (m+1)
  have b2 := emb_bij (R := R) f2 hf2 {(F.e z).1} isClosed_singleton
    (by
      rw [singleton_subset_iff]
      exact ⟨⟨(F.e z).1, hyO, hz0⟩, rfl⟩) _ hA2 hm2 (m+1)
  have hmι : Set.MapsTo ι ({yT}ᶜ) ({(F.e z).1}ᶜ) := fun w hw h =>
    hw (Subtype.ext (Subtype.ext h))
  have hcomp : ∀ v, pm (R := R) _ _ ι hmι (m+1) (pm _ _ f1 hm1 (m+1) v) =
      pm _ _ f2 hm2 (m+1) v := by
    intro v
    rw [pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _
  have bι : Function.Bijective (pm (R := R) _ _ ι hmι (m+1)) := by
    constructor
    · intro a c hac
      obtain ⟨a', rfl⟩ := b1.surjective a
      obtain ⟨c', rfl⟩ := b1.surjective c
      rw [hcomp, hcomp] at hac
      rw [b2.injective hac]
    · intro w
      obtain ⟨v, hv⟩ := b2.surjective w
      exact ⟨_, (hcomp v).trans hv⟩
  have hE := simplex_gen_point (B F.p F.t F.ht) R (F.e z).1 hcoord
  have hTfree : Function.Bijective (fun r : R => r • ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R
      ({yT}ᶜ : Set F.e.target) (m+1) (single R σT 1)) := by
    refine (free_push ι _ _ hmι (m+1) bι _ hrel).1 ?_
    rw [hισ]
    exact hE.2
  have hmg : Set.MapsTo g ({yT}ᶜ) ({z}ᶜ) := fun w hw h =>
    hw ((symm_openEmb F.e).injective (h.trans hgy.symm))
  have bg : Function.Bijective (pm (R := R) _ _ g hmg (m+1)) := by
    refine emb_bij (R := R) g (symm_openEmb F.e) {z} isClosed_singleton ?_ _ ?_ hmg (m+1)
    · rw [singleton_subset_iff]
      exact ⟨yT, hgy⟩
    · ext w
      refine not_congr ?_
      constructor
      · intro h
        rw [h]
        exact hgy
      · intro h
        exact (symm_openEmb F.e).injective (h.trans hgy.symm)
  refine ⟨?_, ?_⟩
  · have := (pm_cl (R := R) g hmg hrel).1
    rwa [hgσ] at this
  · have := (free_push g _ _ hmg (m+1) bg _ hrel).2 hTfree
    rwa [hgσ] at this

theorem gen_bdry (z : ↥(boundaryPoints (m+1) M)) (hz : z.1 ∈ F.D.1) :
    Rel R ({z}ᶜ : Set ↥(boundaryPoints (m+1) M)) m (F.aM R) ∧
      Function.Bijective (fun r : R => r • ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R
        ({z}ᶜ : Set ↥(boundaryPoints (m+1) M)) m (F.aM R)) := by
  obtain ⟨hzs, hzD⟩ := F.mem_D.1 hz
  have hz0 : (F.e z.1).1 0 = 0 := by
    have h := interiorPoints_iff_chart F.e F.he hzs
    exact le_antisymm (not_lt.mp fun hc => z.2 (h.2 hc)) (F.e z.1).2
  have hy : F.e z.1 ∈ F.e.target := F.e.map_source hzs
  let yT : F.e.target := ⟨F.e z.1, hy⟩
  let g : C(F.e.target, M) := ⟨fun w => F.e.symm w.1, (symm_openEmb F.e).continuous⟩
  have hgy : g yT = z.1 := F.e.left_inv hzs
  let dT : Set F.e.target := g ⁻¹' boundaryPoints (m+1) M
  have hwz : yT ∈ dT := by
    show g yT ∈ boundaryPoints (m+1) M
    rw [hgy]
    exact z.2
  let wz : dT := ⟨yT, hwz⟩
  let σd : C(Pt m, dT) := ⟨fun u => ⟨⟨F.lift (coface m (apex m) u), F.lift_mem _⟩, F.face_mem u⟩,
    ((F.lift_cont.comp (coface m (apex m)).continuous).subtype_mk _).subtype_mk _⟩
  let gd : C(dT, ↥(boundaryPoints (m+1) M)) :=
    ⟨(boundaryPoints (m+1) M).restrictPreimage g, g.continuous.restrictPreimage⟩
  have hgd : IsOpenEmbedding gd :=
    Set.restrictPreimage_isOpenEmbedding (boundaryPoints (m+1) M) (symm_openEmb F.e)
  have hd0 : ∀ w : dT, w.1.1.1 0 = 0 := by
    intro w
    have h := interiorPoints_iff_chart F.e F.he (F.e.map_target w.1.2)
    rw [F.e.right_inv w.1.2] at h
    exact le_antisymm (not_lt.mp fun hc => w.2 (h.2 hc)) w.1.1.2
  let π : C(dT, Eu m) := ⟨fun w => proj m w.1.1.1,
    (proj m).continuous.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_subtype_val))⟩
  let ins : Eu m → Eu (m+1) := fun v =>
    (WithLp.equiv 2 (Fin (m+1) → ℝ)).symm (Fin.cons 0 (fun j => v j))
  have hins0 : ∀ v, ins v 0 = 0 := fun v => rfl
  have hinsS : ∀ v (j : Fin m), ins v j.succ = v j := fun v j => rfl
  have hinsc : Continuous ins := by
    refine (PiLp.continuous_equiv_symm 2 (fun _ : Fin (m+1) => ℝ)).comp
      (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_const
    · exact (EuclideanSpace.proj j).continuous
  have hpins : ∀ v, proj m (ins v) = v := fun v => PiLp.ext fun j => hinsS v j
  have hinsp : ∀ w : dT, ins (π w) = w.1.1.1 := by
    intro w
    refine PiLp.ext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hins0]
      exact (hd0 w).symm
    · rfl
  have hπe : IsEmbedding π := by
    refine IsEmbedding.of_comp π.continuous hinsc ?_
    have e : ins ∘ π = fun w : dT => w.1.1.1 := funext hinsp
    rw [e]
    exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp F.e.open_target
  have hπr : Set.range π = ins ⁻¹' O := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      show ins (π w) ∈ O
      rw [hinsp]
      have h : w.1.1 ∈ Subtype.val ⁻¹' O := by
        rw [hOe]
        exact w.1.2
      exact h
    · intro hv
      have hT : (⟨ins v, le_of_eq (hins0 v).symm⟩ : EuclideanHalfSpace (m+1)) ∈ F.e.target := by
        rw [← hOe]
        exact hv
      have hb : g ⟨_, hT⟩ ∈ boundaryPoints (m+1) M := by
        intro hi
        have h := (interiorPoints_iff_chart F.e F.he (F.e.map_target hT)).1 hi
        rw [F.e.right_inv hT] at h
        exact lt_irrefl (0:ℝ) h
      exact ⟨⟨⟨_, hT⟩, hb⟩, hpins v⟩
  have hπ : IsOpenEmbedding π := by
    refine ⟨hπe, ?_⟩
    rw [hπr]
    exact hO.preimage hinsc
  have hinj : ∀ w : dT, π w = π wz → w = wz := fun w h => hπ.injective h
  have hmπ : Set.MapsTo π ({wz}ᶜ) ({π wz}ᶜ) := fun w hw h => hw (hinj w h)
  have bπ : Function.Bijective (pm (R := R) _ _ π hmπ m) := by
    refine emb_bij (R := R) π hπ {π wz} isClosed_singleton ?_ _ ?_ hmπ m
    · rw [singleton_subset_iff]
      exact ⟨wz, rfl⟩
    · ext w
      refine not_congr ?_
      constructor
      · intro h
        rw [h]
        rfl
      · exact hinj w
  have hap : (B F.p F.t F.ht).coord (apex m) (F.e z.1).1 = 0 := by
    rw [coord_apex F.p F.t F.ht F.hp, hz0, zero_div]
  have hcoord : ∀ i, 0 < (B' F.p F.t F.ht).coord i (π wz) := by
    intro i
    show 0 < (B' F.p F.t F.ht).coord i (proj m (F.e z.1).1)
    rw [facet_coord F.p F.t F.ht _ hap]
    exact D0_pos F.p F.t F.ht _ hzD _ (Fin.succAbove_ne _ _)
  have hπσ : push R m π (single R σd 1) = single R (affE (B' F.p F.t F.ht)) 1 := by
    rw [push_single]
    congr 1
    refine ContinuousMap.ext fun u => ?_
    have e : affE (B F.p F.t F.ht) (coface m (apex m) u) =
        affE (fun j => B F.p F.t F.ht ((apex m).succAbove j)) u :=
      DFunLike.congr_fun (affE_comp_coface (B F.p F.t F.ht) (apex m)) u
    show proj m (affE (B F.p F.t F.ht) (coface m (apex m) u)) = affE (B' F.p F.t F.ht) u
    rw [e]
    exact proj_facet F.p F.t F.ht u
  have hgσ : push R m gd (single R σd 1) = F.aM R := by
    rw [push_single]
    rfl
  have hrel : Rel R ({wz}ᶜ : Set dT) m (single R σd 1) := by
    have hav : ∀ (k : ℕ) (hk : m = k+1), True := fun _ _ => trivial
    have key : ∀ (b : AffineBasis (Fin (m+1)) ℝ (Eu m)) (τ : C(Pt m, dT))
        (hτ : ∀ u, π (τ u) = affE b u) (hb : ∀ i, 0 < b.coord i (π wz)),
        Rel R ({wz}ᶜ : Set dT) m (single R τ 1) := by
      clear hav hπσ hgσ hcoord
      intro b τ hτ hb
      revert b τ
      generalize hw : wz = w'
      clear hw hmπ bπ hinj
      intro b τ hτ hb
      have gen : ∀ (k : ℕ) (b : AffineBasis (Fin (k+1)) ℝ (Eu m)) (τ : C(Pt k, dT))
          (_ : ∀ u, π (τ u) = affE b u) (_ : ∀ i, 0 < b.coord i (π w')),
          Rel R ({w'}ᶜ : Set dT) k (single R τ 1) := by
        intro k b τ hτ hb
        cases k with
        | zero => exact rel_zero _ _
        | succ k =>
          rw [rel_succ, bd_single]
          refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1))
          rintro _ ⟨u, rfl⟩ h
          have h' : affE b (coface k i u) = π w' := by
            rw [← hτ]
            exact congrArg π h
          exact face_avoid b _ hb i u h'
      exact gen m b τ hτ hb
    refine key (B' F.p F.t F.ht) σd (fun u => ?_) hcoord
    have e : affE (B F.p F.t F.ht) (coface m (apex m) u) =
        affE (fun j => B F.p F.t F.ht ((apex m).succAbove j)) u :=
      DFunLike.congr_fun (affE_comp_coface (B F.p F.t F.ht) (apex m)) u
    show proj m (affE (B F.p F.t F.ht) (coface m (apex m) u)) = affE (B' F.p F.t F.ht) u
    rw [e]
    exact proj_facet F.p F.t F.ht u
  have hE := simplex_gen_point (B' F.p F.t F.ht) R (π wz) hcoord
  have hdfree : Function.Bijective (fun r : R => r • ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R
      ({wz}ᶜ : Set dT) m (single R σd 1)) := by
    refine (free_push π _ _ hmπ m bπ _ hrel).1 ?_
    rw [hπσ]
    exact hE.2
  have hgdz : gd wz = z := Subtype.ext hgy
  have hmg : Set.MapsTo gd ({wz}ᶜ) ({z}ᶜ) := fun w hw h =>
    hw (hgd.injective (h.trans hgdz.symm))
  have bg : Function.Bijective (pm (R := R) _ _ gd hmg m) := by
    refine emb_bij (R := R) gd hgd {z} isClosed_singleton ?_ _ ?_ hmg m
    · rw [singleton_subset_iff]
      exact ⟨wz, hgdz⟩
    · ext w
      refine not_congr ?_
      constructor
      · intro h
        rw [h]
        exact hgdz
      · intro h
        exact hgd.injective (h.trans hgdz.symm)
  refine ⟨?_, ?_⟩
  · have := (pm_cl (R := R) gd hmg hrel).1
    rwa [hgσ] at this
  · have := (free_push gd _ _ hmg m bg _ hrel).2 hdfree
    rwa [hgσ] at this

/-- The relative fundamental class freely generates every stalk over `D`. -/
theorem cl_gen (z : M) (hz : z ∈ F.D.1) :
    Function.Bijective (fun r : R =>
      r • F.cl R ⟨{z}, isCompact_singleton⟩ (singleton_subset_iff.mpr hz)) := by
  by_cases hzb : z ∈ boundaryPoints (m+1) M
  · have e : SA (m := m) ⟨{z}, isCompact_singleton⟩ =
        ({⟨z, hzb⟩}ᶜ : Set ↥(boundaryPoints (m+1) M)) := by
      ext y
      refine not_congr ?_
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    have hg := F.gen_bdry R ⟨z, hzb⟩ hz
    have hg' : Rel R (SA (m := m) ⟨{z}, isCompact_singleton⟩) m (F.aM R) ∧
        Function.Bijective (fun r : R => r • ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R
          (SA (m := m) ⟨{z}, isCompact_singleton⟩) m (F.aM R)) := by
      rw [e]
      exact hg
    have hp := pair_gen (SA (m := m) ⟨{z}, isCompact_singleton⟩) (mm m) 0 (-1) m h0
      (by norm_num) (F.aM R) hg'.1 hg'.2 1 (by norm_num)
    change Function.Bijective (fun r : R => r •
      cls (shiftComplex (cone (uK (m := m) (M := M) R ⟨{z}, isCompact_singleton⟩)) (-1)) 0
        (sh0 (uK (m := m) (M := M) R ⟨{z}, isCompact_singleton⟩)
          (F.α0 R ⟨{z}, isCompact_singleton⟩) (F.β0 R ⟨{z}, isCompact_singleton⟩))
        (F.coc_d R _ (singleton_subset_iff.mpr hz)))
    refine cone_free_left (uK (m := m) (M := M) R ⟨{z}, isCompact_singleton⟩) ?_
      (F.α0 R ⟨{z}, isCompact_singleton⟩) (F.β0 R ⟨{z}, isCompact_singleton⟩)
      (F.coc_d R _ (singleton_subset_iff.mpr hz)) ?_ ?_
    · exact amb_acyclic R (m+1) M (mm m) hzb
    · exact hp.1
    · exact hp.2
  · have hg := F.gen_int R z hz hzb
    have hp := pair_gen (({z} : Set M)ᶜ) (mm m) (-1) (-2) (m+1) h1 (by norm_num) (F.bM R)
      hg.1 hg.2 0 (by norm_num)
    have hA : SA (m := m) ⟨{z}, isCompact_singleton⟩ = Set.univ := by
      rw [SA, Set.compl_univ_iff, Set.eq_empty_iff_forall_not_mem]
      intro y hy
      have h : y.1 = z := hy
      exact hzb (h ▸ y.2)
    change Function.Bijective (fun r : R => r •
      cls (shiftComplex (cone (uK (m := m) (M := M) R ⟨{z}, isCompact_singleton⟩)) (-1)) 0
        (sh0 (uK (m := m) (M := M) R ⟨{z}, isCompact_singleton⟩)
          (F.α0 R ⟨{z}, isCompact_singleton⟩) (F.β0 R ⟨{z}, isCompact_singleton⟩))
        (F.coc_d R _ (singleton_subset_iff.mpr hz)))
    refine cone_free_right (uK (m := m) (M := M) R ⟨{z}, isCompact_singleton⟩) ?_
      (F.α0 R ⟨{z}, isCompact_singleton⟩) (F.β0 R ⟨{z}, isCompact_singleton⟩)
      (F.coc_d R _ (singleton_subset_iff.mpr hz)) ?_ ?_
    · exact fun q x => regrade_X_zero (singularPair R (SA (m := m) ⟨{z}, isCompact_singleton⟩))
        (mm m) q (pair_univ_zero _ hA) x
    · exact hp.1
    · exact hp.2

theorem cl_gen' (K : KSet M) (z : M) (hK : K.1 = {z}) (hD : K.1 ⊆ F.D.1) :
    Function.Bijective (fun r : R => r • F.cl R K hD) := by
  obtain ⟨K, hKc⟩ := K
  dsimp only at hK
  subst hK
  exact F.cl_gen R z (singleton_subset_iff.mp hD)

theorem D_sub_of (U : Set M) (hU : ∀ y : EuclideanHalfSpace (m+1),
    dist y.1 F.p ≤ 2 * F.t → F.e.symm y ∈ U) : F.D.1 ⊆ U := by
  rintro _ ⟨y, hy, rfl⟩
  exact hU y (simplex_near F.p F.t F.ht _ (D0_nonneg F.p F.t F.ht _ hy))

end Frame

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
