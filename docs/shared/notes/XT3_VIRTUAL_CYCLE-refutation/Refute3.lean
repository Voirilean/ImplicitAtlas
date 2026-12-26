import ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.Projections
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.GA.Restriction.Boundary
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Basic

/-! Refutations of the conjuncts "deformation manifold", "boundary tame embedding",
"extension map" and "oriented comparison" of `VA.VirtualCycle`, and a conditional refutation
of the pair sequence statement. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas (KSet)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- One covering group (trivial) and one obstruction line for every index. -/
def lab (κ : Type) : GA.Labels.{0,0} κ where
  Γ := fun _ => Unit
  group := fun _ => inferInstanceAs (Group Unit)
  finiteGroup := fun _ => inferInstanceAs (Fintype Unit)
  E := fun _ => ℝ
  normed := fun _ => inferInstanceAs (NormedAddCommGroup ℝ)
  normedSpace := fun _ => inferInstanceAs (NormedSpace ℝ ℝ)
  finiteDimensional := fun _ => inferInstanceAs (FiniteDimensional ℝ ℝ)
  ρ := fun _ => 1

theorem gamma_sub (κ : Type) (I : Finset κ) : Subsingleton (GA.Gamma (lab κ) I) :=
  ⟨fun _ _ => funext fun _ => rfl⟩

theorem dimE_lab (κ : Type) (I : Finset κ) : GA.dimE (lab κ) I = I.card := by
  show (∑ _a ∈ I, Module.finrank ℝ ℝ) = I.card
  simp

/-! ## Items 2a and 2b: a half line thickening over the empty space -/

namespace Half

def ch : GA.Charts.{0,0,0} (lab Unit) where
  space I := {z : ℝ // 0 ≤ z ∧ I ≠ ∅}
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord _ _ _ := (1 : ℝ)
  continuous_coord _ _ := continuous_const
  coord_act _ _ _ _ := rfl
  foot I J := {_x | J = I}
  foot_open I J _ := by
    by_cases h : J = I <;> simp [h]
  foot_act _ _ _ _ _ h := h
  reg _ := Set.univ
  reg_act _ _ _ h := h
  bd _ := {z | z.1 = 0}
  bd_closed _ := isClosed_eq continuous_subtype_val continuous_const
  bd_act _ _ _ h := h

instance : IsEmpty (ch.space ∅) := ⟨fun y => y.2.2 rfl⟩

theorem extra_sub {I J : Finset Unit} {y : ch.space J} (hy : y ∈ GA.extraZero ch I J) :
    J ⊆ I := by
  intro a ha
  by_contra h
  exact one_ne_zero (α := ℝ) (hy ⟨a, ha⟩ h)

theorem mem_extra_self (J : Finset Unit) (y : ch.space J) : y ∈ GA.extraZero ch J J :=
  fun a ha => absurd a.2 ha

def psiFun (I J : Finset Unit) (h : I ⊆ J) (y : GA.extraZero ch I J) : ch.foot I J :=
  ⟨⟨y.1.1, y.1.2.1, by
      have e : J = I := Finset.Subset.antisymm (extra_sub y.2) h
      have z := y.1.2.2
      rwa [e] at z⟩, Finset.Subset.antisymm (extra_sub y.2) h⟩

theorem psiFun_cont (I J : Finset Unit) (h : I ⊆ J) : Continuous (psiFun I J h) :=
  Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) _

theorem psiFun_open (I J : Finset Unit) (h : I ⊆ J) : IsOpenMap (psiFun I J h) := by
  intro U hU
  by_cases e : J = I
  · subst e
    let g : ch.foot J J → GA.extraZero ch J J := fun x => ⟨x.1, mem_extra_self J x.1⟩
    have hg : Continuous g := Continuous.subtype_mk continuous_subtype_val _
    have : psiFun J J h '' U = g ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have : g (psiFun J J h y) = y := Subtype.ext (Subtype.ext rfl)
        show g (psiFun J J h y) ∈ U
        rwa [this]
      · intro hx
        exact ⟨g x, hx, Subtype.ext (Subtype.ext rfl)⟩
    rw [this]
    exact hU.preimage hg
  · have : psiFun I J h '' U = ∅ := by
      rw [Set.image_eq_empty]
      exact Set.eq_empty_of_forall_not_mem fun y _ =>
        e (Finset.Subset.antisymm (extra_sub y.2) h)
    rw [this]
    exact isOpen_empty

def tr : GA.Footprints ch where
  psi I J h := psiFun I J h
  cont I J h := psiFun_cont I J h
  opn I J h := psiFun_open I J h
  surj I J h x := by
    have e : J = I := x.2
    have z : I ≠ ∅ := x.1.2.2
    refine ⟨⟨(⟨x.1.1, x.1.2.1, by rw [e]; exact z⟩ : ch.space J), fun a ha => ?_⟩,
      Subtype.ext (Subtype.ext rfl)⟩
    exact absurd (show a.val ∈ I from e ▸ a.2) ha
  orbit I J h y z := by
    constructor
    · intro H
      have h1 : y.1.1 = z.1.1 := congrArg (fun w : ch.foot I J => w.1.1) H
      exact ⟨1, (gamma_sub Unit I).elim _ _, Subtype.ext h1⟩
    · rintro ⟨_, _, hg⟩
      have h1 : y.1.1 = z.1.1 := congrArg (fun w : ch.space J => w.1) hg
      exact Subtype.ext (Subtype.ext h1)
  equivariant _ _ _ _ _ := rfl

theorem foot_iff (I J : Finset Unit) (y : ch.space J) (x : ch.space I) :
    GA.Foot tr I J y x ↔ J = I ∧ y.1 = x.1 := by
  constructor
  · rintro ⟨h, z, e⟩
    exact ⟨Finset.Subset.antisymm (extra_sub z) h, congrArg (fun w : ch.space I => w.1) e⟩
  · rintro ⟨e, hv⟩
    subst e
    exact ⟨Finset.Subset.refl _, mem_extra_self _ _, Subtype.ext hv⟩

instance (I : Finset Unit) : Subsingleton (GA.E (lab Unit) (I \ I)) :=
  ⟨fun _ _ => funext fun a => by
    have h := Finset.mem_sdiff.1 a.2
    exact (h.2 h.1).elim⟩

theorem proj (I : Finset Unit) (y : ch.space I) : GA.LocalProjection ch 0 I I y := by
  have hI : I ≠ ∅ := y.2.2
  have hu : I = {()} := by
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hI
    refine Finset.Subset.antisymm (fun b _ => Finset.mem_singleton.2 rfl) ?_
    intro b hb
    exact ha
  have hdim : GA.dimE (lab Unit) I = 1 := by rw [dimE_lab, hu]; rfl
  haveI : Subsingleton (VFC.Rn 0) := ⟨fun a b => by
    ext i
    exact i.elim0⟩
  have hadd : ∀ (z : ch.space I) (w : GA.E (lab Unit) (I \ I)), w = GA.added ch I I z :=
    fun z w => Subsingleton.elim _ _
  rcases eq_or_lt_of_le y.2.1 with h0 | hpos
  · right
    refine ⟨0, by rw [hdim]; rfl, ?_⟩
    let e : ch.space I ≃ₜ ((Set.Ici (0 : ℝ) × VFC.Rn 0) × GA.E (lab Unit) (I \ I)) :=
      { toFun := fun z => ((⟨z.1, z.2.1⟩, 0), 0)
        invFun := fun p => ⟨p.1.1.1, p.1.1.2, hI⟩
        left_inv := fun z => Subtype.ext rfl
        right_inv := fun p =>
          Prod.ext (Prod.ext (Subtype.ext rfl) (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
        continuous_toFun :=
          Continuous.prod_mk
            (Continuous.prod_mk (Continuous.subtype_mk continuous_subtype_val _) continuous_const)
            continuous_const
        continuous_invFun :=
          Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)) _ }
    refine ⟨e.toPartialHomeomorph, trivial, h0.symm, fun z _ => ⟨hadd z _, ?_⟩⟩
    exact Iff.rfl
  · left
    refine ⟨1, by rw [hdim]; rfl, ?_⟩
    have hfin : Module.finrank ℝ ℝ = Module.finrank ℝ (VFC.Rn 1) := by simp
    let φ : ℝ ≃L[ℝ] VFC.Rn 1 := ContinuousLinearEquiv.ofFinrankEq hfin
    let e : PartialHomeomorph (ch.space I) (VFC.Rn 1 × GA.E (lab Unit) (I \ I)) :=
      { toFun := fun z => (φ z.1, 0)
        invFun := fun v => ⟨max (φ.symm v.1) 0, le_max_right _ _, hI⟩
        source := {z | 0 < z.1}
        target := {v | 0 < φ.symm v.1}
        map_source' := fun z hz => by
          show 0 < φ.symm (φ z.1)
          rw [φ.symm_apply_apply]
          exact hz
        map_target' := fun v hv => show (0 : ℝ) < max (φ.symm v.1) 0 from lt_max_of_lt_left hv
        left_inv' := fun z _ => Subtype.ext (by
          show max (φ.symm (φ z.1)) 0 = z.1
          rw [φ.symm_apply_apply, max_eq_left z.2.1])
        right_inv' := fun v hv => Prod.ext (by
          show φ (max (φ.symm v.1) 0) = v.1
          rw [max_eq_left (le_of_lt hv), φ.apply_symm_apply]) (Subsingleton.elim _ _)
        open_source := isOpen_lt continuous_const continuous_subtype_val
        open_target := isOpen_lt continuous_const (φ.symm.continuous.comp continuous_fst)
        continuousOn_toFun :=
          (Continuous.prod_mk (φ.continuous.comp continuous_subtype_val)
            continuous_const).continuousOn
        continuousOn_invFun :=
          (Continuous.subtype_mk ((φ.symm.continuous.comp continuous_fst).max
            continuous_const) _).continuousOn }
    exact ⟨e, hpos, fun z hz => ⟨hadd z _, fun hbd => (ne_of_gt hz) hbd⟩⟩

def atl : GA.Atlas Empty Unit 0 where
  lab := lab Unit
  charts := ch
  transitions := tr
  base :=
    { toEquiv := Equiv.equivOfIsEmpty Empty (ch.space ∅)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  compatible := by
    refine ⟨fun I x y => ?_, fun I J K hIJ hJK z x => ?_, fun _ _ _ _ _ _ _ => rfl,
      fun I => Set.eq_univ_of_forall fun _ => rfl, fun I J K hIJ hIK => ?_,
      fun I J K _ y x hf => ?_, fun I J y x hf => ?_⟩
    · rw [foot_iff]
      constructor
      · intro h
        exact Subtype.ext h.2.symm
      · intro h
        exact ⟨rfl, by rw [h]⟩
    · rw [foot_iff]
      constructor
      · intro e
        have e1 : J = I := Finset.Subset.antisymm (by rw [← e.1]; exact hJK) hIJ
        have e2 : K = J := e.1.trans e1.symm
        have hz : J ≠ ∅ := by rw [← e2]; exact z.2.2
        exact ⟨(⟨z.1, z.2.1, hz⟩ : ch.space J), (foot_iff _ _ _ _).2 ⟨e2, rfl⟩,
          (foot_iff _ _ _ _).2 ⟨e1, e.2⟩⟩
      · rintro ⟨y, h1, h2⟩
        rw [foot_iff] at h1 h2
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · ext w
      show (J = I ∧ K = I) ↔ J ∪ K = I
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2, Finset.union_self]
      · intro e
        exact ⟨Finset.Subset.antisymm (by rw [← e]; exact Finset.subset_union_left) hIJ,
          Finset.Subset.antisymm (by rw [← e]; exact Finset.subset_union_right) hIK⟩
    · rw [foot_iff] at hf
      show (K = I) ↔ (K = J)
      rw [hf.1]
    · rw [foot_iff] at hf
      show y.1 = 0 ↔ x.1 = 0
      rw [hf.2]
  reg_open _ := isOpen_univ
  lifts I J _ y x hf _ := by
    rw [foot_iff] at hf
    obtain ⟨e, -⟩ := hf
    subst e
    exact ⟨Set.mem_univ _, proj _ y, fun _ _ _ => (gamma_sub Unit _).elim _ _⟩
  covering x := x.elim

theorem positive_one : positiveIndex (fun _ : Unit => (1 : ℝ)) = {()} := by
  ext a
  simp

theorem mem (s : ℝ) :
    ((fun _ => (1 : ℝ)), (fun _ : Unit => (1 : ℝ)),
      (⟨max s 0, le_max_right _ _, Finset.singleton_ne_empty ()⟩ : ch.space {()})) ∈
      deform atl {()} {()} := by
  refine ⟨Finset.Subset.refl _, Set.mem_univ _, fun _ => zero_le_one,
    fun a ha => absurd (Finset.mem_singleton.2 rfl) ha, fun a => ?_, ?_⟩
  · show (1 : ℝ) = (1 : ℝ) • (1 : ℝ)
    rw [one_smul]
  · have key : ∀ (K : Finset Unit), K = {()} → ∃ y ∈ atl.charts.reg K,
        GA.Foot atl.transitions K {()}
          (⟨max s 0, le_max_right _ _, Finset.singleton_ne_empty ()⟩ : ch.space {()}) y := by
      intro K hK
      subst hK
      exact ⟨_, Set.mem_univ _, (foot_iff _ _ _ _).2 ⟨rfl, rfl⟩⟩
    exact key _ positive_one

def pt (s : ℝ) : ↥(deform atl {()} {()}) := ⟨_, mem s⟩

theorem continuous_pt : Continuous pt :=
  Continuous.subtype_mk
    (Continuous.prod_mk continuous_const
      (Continuous.prod_mk continuous_const
        (Continuous.subtype_mk (continuous_id.max continuous_const) _))) _

theorem pt_zero_bd : pt 0 ∈ boundaryPart atl {()} {()} := by
  show max (0 : ℝ) 0 = 0
  simp

theorem not_deformationManifold : ¬ DeformationManifoldStatement (A := atl) {()} {()} := by
  rintro ⟨n, H, hs, hr, I₀, C, -, hcov, hopen, -, hbd⟩
  have hfr := (hbd (pt 0)).2 (Or.inl pt_zero_bd)
  have hmem : (pt 0) ∈ ⋃ e ∈ C, e.source := hcov ▸ Set.mem_univ _
  obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.1 hmem
  have h1 := hfr e he hx
  obtain ⟨-, ht, hsub⟩ := hopen e he
  exact h1.2 (interior_maximal hsub ht (e.map_source hx))

theorem not_boundaryTame : ¬ BoundaryTameEmbeddingStatement (A := atl) {()} {()} := by
  rintro ⟨n, H, hs, hr, I₀, C, B, -, -, -, -, hBcov, hBopen, htame⟩
  have hmem : (⟨pt 0, pt_zero_bd⟩ : ↥(boundaryPart atl {()} {()})) ∈ ⋃ e ∈ B, e.source :=
    hBcov ▸ Set.mem_univ _
  obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.1 hmem
  obtain ⟨e', _, hsrc, hval⟩ := htame e he
  have hx' : pt 0 ∈ e'.source := by
    have h := hx
    rw [hsrc] at h
    exact h
  have hU : IsOpen (e'.source ∩ e' ⁻¹' e.target) := e'.isOpen_inter_preimage (hBopen e he).2.1
  have h0U : pt 0 ∈ e'.source ∩ e' ⁻¹' e.target := by
    refine ⟨hx', ?_⟩
    have h := e.map_source hx
    rwa [hval _ hx] at h
  have hsub : e'.source ∩ e' ⁻¹' e.target ⊆ boundaryPart atl {()} {()} := by
    rintro q ⟨hq, hqt⟩
    have hb : e.symm (e' q) ∈ e.source := e.map_target hqt
    have h1 : e (e.symm (e' q)) = e' q := e.right_inv hqt
    rw [hval _ hb] at h1
    have hb' : (e.symm (e' q)).val ∈ e'.source := by
      have h := hb
      rw [hsrc] at h
      exact h
    have h2 := e'.injOn hb' hq h1
    rw [← h2]
    exact (e.symm (e' q)).property
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage continuous_pt) 0 h0U
  have h3 : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h4 := hsub (hball h3)
  change max (ε / 2) 0 = 0 at h4
  rw [max_eq_left (by linarith)] at h4
  linarith

theorem not_virtualCycle_manifold : ¬ VirtualCycle := fun H =>
  not_deformationManifold (H.deformationManifold atl {()} {()} (by positivity))

theorem not_virtualCycle_boundaryTame : ¬ VirtualCycle := fun H =>
  not_boundaryTame (H.boundaryTameEmbedding atl {()} {()} (by positivity))

end Half

/-! ## Items 2c, 4 and 6: the point, with possibly some empty extra charts -/

namespace Pt

variable (κ : Type) [DecidableEq κ]

def ch : GA.Charts.{0,0,0} (lab κ) where
  space I := {_u : Unit // I = ∅}
  topology _ := inferInstance
  hausdorff _ := inferInstance
  act _ _ := id
  act_continuous _ _ := continuous_id
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  coord _ _ _ := (0 : ℝ)
  continuous_coord _ _ := continuous_const
  coord_act _ _ _ _ := rfl
  foot I J := {_x | J = ∅}
  foot_open I J _ := by
    by_cases h : J = ∅ <;> simp [h]
  foot_act _ _ _ _ _ h := h
  reg _ := Set.univ
  reg_act _ _ _ h := h
  bd _ := ∅
  bd_closed _ := isClosed_empty
  bd_act _ _ _ h := h

instance (I : Finset κ) : Subsingleton ((ch κ).space I) :=
  inferInstanceAs (Subsingleton {_u : Unit // I = ∅})
instance (I : Finset κ) : DiscreteTopology ((ch κ).space I) :=
  inferInstanceAs (DiscreteTopology {_u : Unit // I = ∅})

theorem extra_all (I J : Finset κ) (y : (ch κ).space J) : y ∈ GA.extraZero (ch κ) I J :=
  fun _ _ => rfl

def tr : GA.Footprints (ch κ) where
  psi I J h y :=
    ⟨(⟨(), by
        have e : J = ∅ := y.1.2
        rw [e] at h
        exact Finset.subset_empty.1 h⟩ : (ch κ).space I), y.1.2⟩
  cont _ _ _ := continuous_of_discreteTopology
  opn _ _ _ _ _ := isOpen_discrete _
  surj I J h x :=
    ⟨⟨(⟨(), x.2⟩ : (ch κ).space J), extra_all κ I J _⟩,
      Subtype.ext (Subsingleton.elim (α := (ch κ).space I) _ _)⟩
  orbit I J h y z := by
    constructor
    · intro _
      exact ⟨1, (gamma_sub κ I).elim _ _, Subsingleton.elim (α := (ch κ).space J) _ _⟩
    · intro _
      exact Subtype.ext (Subsingleton.elim (α := (ch κ).space I) _ _)
  equivariant _ _ _ _ _ := Subsingleton.elim (α := (ch κ).space _) _ _

theorem foot_iff (I J : Finset κ) (y : (ch κ).space J) (x : (ch κ).space I) :
    GA.Foot (tr κ) I J y x ↔ I ⊆ J := by
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, extra_all κ I J y, Subsingleton.elim (α := (ch κ).space I) _ _⟩

theorem proj (I J : Finset κ) (y : (ch κ).space J) (hIJ : I ⊆ J) :
    GA.LocalProjection (ch κ) 0 I J y := by
  have hJ : J = ∅ := y.2
  have hI : I = ∅ := by
    rw [hJ] at hIJ
    exact Finset.subset_empty.1 hIJ
  have hE : Subsingleton (GA.E (lab κ) (J \ I)) := ⟨fun _ _ => funext fun a =>
    (Finset.not_mem_empty a.1
      (Finset.mem_of_subset (le_of_eq hJ) (Finset.mem_sdiff.1 a.2).1)).elim⟩
  haveI : Subsingleton (VFC.Rn 0) := ⟨fun a b => by
    ext i
    exact i.elim0⟩
  left
  refine ⟨0, by rw [hI, dimE_lab]; rfl, ?_⟩
  let e : (ch κ).space J ≃ₜ (VFC.Rn 0 × GA.E (lab κ) (J \ I)) :=
    { toFun := fun _ => (0, 0)
      invFun := fun _ => y
      left_inv := fun _ => Subsingleton.elim (α := (ch κ).space J) _ _
      right_inv := fun _ => Subsingleton.elim _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact ⟨e.toPartialHomeomorph, trivial,
    fun z _ => ⟨Subsingleton.elim _ _, Set.not_mem_empty _⟩⟩

def atl : GA.Atlas Unit κ 0 where
  lab := lab κ
  charts := ch κ
  transitions := tr κ
  base :=
    { toFun := fun _ => (⟨(), rfl⟩ : (ch κ).space ∅)
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun _ => Subsingleton.elim (α := (ch κ).space ∅) _ _
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  compatible := by
    refine ⟨fun I x y => ?_, fun I J K hIJ hJK z x => ?_, fun _ _ _ _ _ _ _ => rfl,
      fun I => Set.eq_univ_of_forall fun x => x.2, fun I J K _ _ => ?_,
      fun I J K _ y x _ => ?_, fun _ _ _ _ _ => ?_⟩
    · exact ⟨fun _ => Subsingleton.elim (α := (ch κ).space I) _ _,
        fun _ => (foot_iff κ _ _ _ _).2 (Finset.Subset.refl _)⟩
    · rw [foot_iff]
      constructor
      · intro _
        have hz : K = ∅ := z.2
        have hJ : J = ∅ := by
          rw [hz] at hJK
          exact Finset.subset_empty.1 hJK
        exact ⟨(⟨(), hJ⟩ : (ch κ).space J), (foot_iff κ _ _ _ _).2 hJK,
          (foot_iff κ _ _ _ _).2 hIJ⟩
      · intro _
        exact hIJ.trans hJK
    · ext w
      show (J = ∅ ∧ K = ∅) ↔ J ∪ K = ∅
      rw [Finset.union_eq_empty]
    · show (K = ∅) ↔ (K = ∅)
      exact Iff.rfl
    · exact iff_of_false (Set.not_mem_empty _) (Set.not_mem_empty _)
  reg_open _ := isOpen_univ
  lifts I J h y x _ _ :=
    ⟨Set.mem_univ _, proj κ I J y h, fun _ _ _ => (gamma_sub κ J).elim _ _⟩
  covering _ :=
    ⟨∅, (⟨(), rfl⟩ : (ch κ).space ∅), Set.mem_univ _,
      (foot_iff κ _ _ _ _).2 (Finset.Subset.refl _)⟩

/-! ### Item 2c: the extension map -/

def emb : Empty ↪ Unit := ⟨fun a => a.elim, fun a => a.elim⟩

def top : KSet Unit := ⟨Set.univ, isCompact_univ⟩

theorem image_emb : Finset.image emb (∅ : Finset Empty) = ∅ := Finset.image_empty _

theorem mem_small :
    ((0 : GA.E (atl Empty).lab Finset.univ), (0 : Empty → ℝ),
      (⟨(), rfl⟩ : (atl Empty).charts.space ∅)) ∈ deform (atl Empty) ∅ ∅ := by
  refine ⟨Finset.Subset.refl _, Set.mem_univ _, fun a => a.elim, fun a => a.elim,
    fun a => (Finset.not_mem_empty _ a.2).elim, ?_⟩
  have h : positiveIndex (0 : Empty → ℝ) = ∅ := Finset.eq_empty_of_forall_not_mem fun a => a.elim
  exact ⟨(⟨(), h⟩ : (ch Empty).space _), Set.mem_univ _,
    (foot_iff Empty _ _ _ _).2 (le_of_eq h)⟩

theorem mem_big :
    ((0 : GA.E (atl Unit).lab Finset.univ), (0 : Unit → ℝ),
      (⟨(), image_emb⟩ : (atl Unit).charts.space (Finset.image emb ∅))) ∈
      deform (atl Unit) (Finset.image emb ∅) (Finset.image emb ∅) := by
  refine ⟨Finset.Subset.refl _, Set.mem_univ _, fun _ => le_rfl, fun _ _ => rfl,
    fun a => ?_, ?_⟩
  · exact (Finset.not_mem_empty a.1 (Finset.mem_of_subset (le_of_eq image_emb) a.2)).elim
  · have h : positiveIndex (0 : Unit → ℝ) = ∅ := by
      ext a
      simp
    exact ⟨(⟨(), h⟩ : (ch Unit).space _), Set.mem_univ _,
      (foot_iff Unit _ _ _ _).2 (le_trans (le_of_eq h) (Finset.empty_subset _))⟩

theorem not_extensionMap :
    ¬ ExtensionMapStatement (A := atl Empty) (I := ∅) (J := ∅) (A' := atl Unit) (f := emb)
      (I' := ∅) (J' := ∅) (hI := Finset.Subset.refl _) (hI' := Finset.Subset.refl _)
      (hJ := Finset.Subset.refl _) (K := top) := by
  intro h
  let pad : ContinuousMap ↥(deform (atl Empty) ∅ ∅)
      ↥(deform (atl Unit) (Finset.image emb ∅) (Finset.image emb ∅)) :=
    ⟨fun _ => ⟨_, mem_big⟩, continuous_const⟩
  have hsmall : ∀ p : ↥(deform (atl Empty) ∅ ∅), p ∈ supp (atl Empty) ∅ ∅ top := by
    intro p
    exact ⟨funext fun a => a.1.elim, (), Set.mem_univ _,
      (foot_iff Empty _ _ _ _).2 (Finset.Subset.refl _)⟩
  have hbig : ∀ p, pad p ∈ supp (atl Unit) (Finset.image emb ∅) (Finset.image emb ∅) top :=
    fun p => ⟨rfl, (), Set.mem_univ _, (foot_iff Unit _ _ _ _).2 (Finset.empty_subset _)⟩
  obtain ⟨Φ, -, -, hcompl, -, hsupp, -⟩ := h pad (fun _ b => b.elim)
    (fun p => iff_of_true (hbig p) (hsmall p))
    (fun _ => iff_of_false (Set.not_mem_empty _) (Set.not_mem_empty _))
  let p0 : ↥(deform (atl Empty) ∅ ∅) := ⟨_, mem_small⟩
  let v : GA.E (atl Unit).lab (Finset.univ \ Finset.image emb Finset.univ) := fun _ => (1 : ℝ)
  have h0 := ((hsupp p0 v).2 (hsmall p0)).1
  have h1 := hcompl p0 v
  rw [h0] at h1
  have hmem : () ∈ (Finset.univ : Finset Unit) \ Finset.image emb Finset.univ := by
    simp
  have h2 := congrFun h1 ⟨(), hmem⟩
  change (0 : ℝ) = 1 at h2
  exact zero_ne_one h2

theorem not_virtualCycle_extension : ¬ VirtualCycle := fun H =>
  not_extensionMap (H.extensionMap (atl Empty) (atl Unit) emb ∅ ∅ ∅ ∅ (Finset.Subset.refl _)
    (Finset.Subset.refl _) (Finset.Subset.refl _) top)

/-! ### The orientation sheaf of the point has a non-zero global section -/

theorem isZero_around {R X : Type} [CommRing R] [TopologicalSpace X] (F : HA.OpenModule R X)
    (S : Set X) (h : ∀ W : HA.OpenAround S, IsZero (F.obj W.1)) :
    IsZero (HA.aroundSections F S) := by
  rw [IsZero.iff_id_eq_zero]
  apply colimit.hom_ext
  intro W
  exact (h W.unop).eq_of_src _ _

theorem sub_of_isZero {R : Type} [Ring R] {M : ModuleCat.{0} R} (h : IsZero M) :
    Subsingleton M := by
  have e : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  refine ⟨fun a b => ?_⟩
  have ha : a = 0 := by simpa using ConcreteCategory.congr_hom e a
  have hb : b = 0 := by simpa using ConcreteCategory.congr_hom e b
  rw [ha, hb]

theorem constant_ne_zero {X : Type} [TopologicalSpace X] (x : X) :
    HA.openGerm (HA.constantPresheaf (X := X) (ModuleCat.of ℚ ℚ)) ⊤ x trivial (1 : ℚ) ≠ 0 := by
  intro h
  let c : Cocone (HA.openAroundDiagram
      (HA.constantPresheaf (X := X) (ModuleCat.of ℚ ℚ)) ({x} : Set X)) :=
    { pt := ModuleCat.of ℚ ℚ
      ι :=
        { app := fun _ => 𝟙 (ModuleCat.of ℚ ℚ)
          naturality := fun _ _ _ => rfl } }
  have h1 := congrArg (fun w => (colimit.desc _ c).hom w) h
  have h2 : HA.openGerm (HA.constantPresheaf (X := X) (ModuleCat.of ℚ ℚ)) ⊤ x trivial ≫
      colimit.desc _ c = 𝟙 (ModuleCat.of ℚ ℚ) := colimit.ι_desc c _
  have h3 := ConcreteCategory.congr_hom h2 (1 : ℚ)
  change (colimit.desc _ c).hom
    (HA.openGerm (HA.constantPresheaf (X := X) (ModuleCat.of ℚ ℚ)) ⊤ x trivial (1 : ℚ)) =
      (1 : ℚ) at h3
  change (colimit.desc _ c).hom
    (HA.openGerm (HA.constantPresheaf (X := X) (ModuleCat.of ℚ ℚ)) ⊤ x trivial (1 : ℚ)) =
      (colimit.desc _ c).hom 0 at h1
  rw [h3, map_zero] at h1
  exact one_ne_zero h1

theorem fiber_ne_zero (O : GA.OrientationSystem Unit ℚ) : ¬ IsZero (O.fiber ()) := by
  intro hz
  obtain ⟨U, hx, ⟨φ⟩⟩ := O.rankOne ()
  have huniv : ∀ (W : Set Unit), () ∈ W → W = {()} := by
    intro W hW
    exact Set.eq_singleton_iff_unique_mem.2 ⟨hW, fun _ _ => rfl⟩
  have hraw : ∀ (u : U), IsZero (HA.openStalk
      (HA.rawInverseOpen (HA.openInclusion U) O.openModule) u) := by
    intro u
    apply isZero_around
    intro W
    change IsZero (HA.aroundSections O.openModule (HA.openInclusion U '' W.1.1))
    have e : HA.openInclusion U '' W.1.1 = {()} := by
      apply huniv
      exact ⟨u, W.2 rfl, rfl⟩
    rw [e]
    exact hz
  have hsec : ∀ s t : (HA.restrictOpen O.openModule U).obj ⊤, s = t := by
    intro s t
    apply Subtype.ext
    funext u
    haveI := sub_of_isZero (hraw u.val)
    exact Subsingleton.elim _ _
  let s : (HA.constantOpen (X := U) (ModuleCat.of ℚ ℚ)).obj ⊤ :=
    HA.germFamilyMap (HA.constantPresheaf (X := U) (ModuleCat.of ℚ ℚ)) ⊤ (1 : ℚ)
  have hs : s = 0 := by
    have key : ∀ a : (HA.constantOpen (X := U) (ModuleCat.of ℚ ℚ)).obj ⊤,
        a = (φ.hom.app (op ⊤)).hom ((φ.inv.app (op ⊤)).hom a) := by
      intro a
      exact (ConcreteCategory.congr_hom (φ.inv_hom_id_app (op ⊤)) a).symm
    rw [key s, key 0]
    exact congrArg _ (hsec _ _)
  have h := congrArg (fun a => a.val ⟨⟨(), hx⟩, trivial⟩) hs
  exact constant_ne_zero (⟨(), hx⟩ : U) h

theorem section_ne_zero (O : GA.OrientationSystem Unit ℚ) (B : Set Unit) (hB : B = ∅) :
    ∃ g : (orientationSections O B).obj top, g ≠ 0 := by
  have hx : ∃ w : O.fiber (), w ≠ 0 := by
    by_contra h
    push_neg at h
    apply fiber_ne_zero O
    haveI : Subsingleton (O.fiber ()) := ⟨fun a b => (h a).trans (h b).symm⟩
    exact ModuleCat.isZero_of_subsingleton _
  obtain ⟨w, hw⟩ := hx
  let inv : O.openModule.Hom (vanishingOpen O B) :=
    { app := fun U => ModuleCat.ofHom (LinearMap.codRestrict (vanishingSubmodule O B U.unop)
        LinearMap.id (fun _ x _ h => by rw [hB] at h; exact (Set.not_mem_empty _ h).elim))
      naturality := fun _ _ _ => rfl }
  have hinv : inv ≫ vanishingIncl O B = 𝟙 O.openModule.diagram := by
    apply NatTrans.ext
    funext U
    rfl
  have h1 : HA.aroundStalkMap inv ({()} : Set Unit) ≫
      HA.aroundStalkMap (vanishingIncl O B) ({()} : Set Unit) = 𝟙 _ := by
    rw [← HA.aroundStalkMap_comp, hinv, HA.aroundStalkMap_id]
  have hsub : ({()} : Set Unit) ⊆ top.1 := Set.subset_univ _
  have hsup : top.1 ⊆ ({()} : Set Unit) := fun _ _ => rfl
  let pK : KSet Unit := ⟨{()}, isCompact_singleton⟩
  let g : (orientationSections O B).obj top :=
    ((orientationSections O B).res pK top hsup).hom ((HA.aroundStalkMap inv {()}).hom w)
  have hval : (valueAt O B top () (Set.mem_univ _)).hom g = w := by
    have h2 : (orientationSections O B).res pK top hsup ≫
        (orientationSections O B).res top pK hsub = 𝟙 _ := by
      rw [(orientationSections O B).res_comp, (orientationSections O B).res_id]
    have h3 := ConcreteCategory.congr_hom h2 ((HA.aroundStalkMap inv {()}).hom w)
    change (HA.aroundStalkMap (vanishingIncl O B) {()}).hom
      (((orientationSections O B).res top pK hsub).hom g) = w
    have h4 : ((orientationSections O B).res top pK hsub).hom g =
        (HA.aroundStalkMap inv {()}).hom w := h3
    rw [h4]
    exact ConcreteCategory.congr_hom h1 w
  refine ⟨g, fun h0 => hw ?_⟩
  rw [← hval, h0, map_zero]

/-! ### Item 4: the absolute identification is not unique -/

def negArrow {F G : HA.KComplex ℚ Unit} (j : HA.KArrow F G) : HA.KArrow F G where
  app K := -(j.app K)
  naturality K L h := by
    rw [Preadditive.comp_neg, Preadditive.neg_comp, j.naturality K L h]

theorem zerothMap_neg {F : HA.KComplex ℚ Unit} {G : HA.CompactModule ℚ Unit}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (K : KSet Unit) :
    zerothMap (negArrow j) K = -(zerothMap j K) := by
  unfold zerothMap negArrow
  simp only [HomologicalComplex.neg_f_apply, Preadditive.neg_comp, Preadditive.comp_neg]

theorem units : GA.UnitsAt (atl Empty).lab ℚ := fun a => a.elim

theorem orientable : GA.LocallyOrientable (atl Empty) :=
  GA.locallyOrientableOver_of_subsingleton (atl Empty) ℤ (fun I => gamma_sub Empty I)

theorem chainShift_zero : chainShift (atl Empty) = 0 := by
  show (0 : ℤ) + (GA.dimE (lab Empty) Finset.univ : ℤ) = 0
  rw [dimE_lab]
  rfl

theorem absolute_neg (O : GA.OrientationSystem Unit ℚ) (u : GA.NormalProductLaws (atl Empty) ℚ)
    (e : GA.OrientationIdentification (atl Empty) ℚ O)
    (j : HA.KArrow (HA.degreeZero (virtualAbs (atl Empty) ℚ units))
      (orientationComplex O ∅))
    (hj : IsAbsoluteOrientationIdentification (atl Empty) ℚ units O u e j) :
    IsAbsoluteOrientationIdentification (atl Empty) ℚ units O u e (negArrow j) := by
  refine ⟨fun K => ?_, fun I K N M _ hM => ?_⟩
  · rw [zerothMap_neg]
    exact (Equiv.neg _).bijective.comp (hj.1 K)
  · exfalso
    change chainShift (atl Empty) - (M : ℤ) = 1 at hM
    rw [chainShift_zero] at hM
    omega

theorem not_orientedComparison :
    ¬ OrientedComparisonStatement (atl Empty) ℚ units := by
  intro H
  obtain ⟨O, e, he⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists
      Empty Unit 0 (atl Empty) ℚ units orientable
  obtain ⟨u, -, -, -, -, ⟨j, hj, huniq⟩, -, -⟩ := (H orientable).2.2.2 O e he
  have heq := huniq _ (absolute_neg O u e j hj)
  obtain ⟨g, hg⟩ := section_ne_zero O ∅ rfl
  obtain ⟨z, hz⟩ := (hj.1 top).2 g
  have h1 := congrArg (fun a => (zerothMap a top).hom z) heq
  simp only at h1
  rw [zerothMap_neg] at h1
  change -((zerothMap j top).hom z) = (zerothMap j top).hom z at h1
  rw [hz] at h1
  have h2 : (2 : ℚ) • g = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel g
  exact hg ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

theorem not_virtualCycle_orientedComparison : ¬ VirtualCycle := fun H =>
  not_orientedComparison (H.orientedComparison (atl Empty) ℚ units)

/-! ### Item 6, conditionally on the identifications of item 4 -/

theorem boundary_empty : (atl Empty).boundary = ∅ := rfl

theorem not_pairSequence (O : GA.OrientationSystem Unit ℚ)
    (Obd : GA.OrientationSystem ↥(atl Empty).boundary ℚ)
    (e : GA.OrientationIdentification (atl Empty) ℚ O)
    (he : GA.CompatibleIdentification (atl Empty) ℚ O e)
    (eb : GA.OrientationIdentification
      (GA.boundaryAtlas (atl Empty) (GA.boundaryRestrictionValid (atl Empty))) ℚ Obd)
    (heb : GA.CompatibleIdentification
      (GA.boundaryAtlas (atl Empty) (GA.boundaryRestrictionValid (atl Empty))) ℚ Obd eb)
    (u : GA.NormalProductLaws (atl Empty) ℚ)
    (jr : HA.KArrow (HA.degreeZero (virtualRel (atl Empty) ℚ units))
      (orientationComplex O (atl Empty).boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs (atl Empty) ℚ units))
      (orientationComplex O ∅))
    (hr : IsRelativeOrientationIdentification (atl Empty) ℚ units O u e jr)
    (ha : IsAbsoluteOrientationIdentification (atl Empty) ℚ units O u e ja) :
    ¬ PairSequenceStatement (A := atl Empty) (R := ℚ) (O := O)
      (hb := GA.boundaryRestrictionValid (atl Empty)) (Obd := Obd) (e := e) (he := he)
      (eb := eb) (heb := heb) (h := units) := by
  intro H
  obtain ⟨_, _, -, -, -, -, sq1, -⟩ := H orientable u jr ja hr ha
  obtain ⟨_, _, -, -, -, -, sq2, -⟩ :=
    H orientable u jr (negArrow ja) hr (absolute_neg O u e ja ha)
  obtain ⟨g, hg⟩ := section_ne_zero O (atl Empty).boundary boundary_empty
  obtain ⟨z, hz⟩ := (hr.1 top).2 g
  have s1 := sq1 top z
  have s2 := sq2 top z
  rw [zerothMap_neg] at s2
  change -((zerothMap ja top).hom _) = _ at s2
  change (zerothMap ja top).hom _ = _ at s1
  rw [s1, hz] at s2
  have hsub : (atl Empty).boundary ⊆ (∅ : Set Unit) := by rw [boundary_empty]
  have hinj : coeffInclusion O (Set.empty_subset (atl Empty).boundary) ≫
      coeffInclusion O hsub = 𝟙 (vanishingOpen O (atl Empty).boundary).diagram := by
    apply NatTrans.ext
    funext U
    rfl
  have h1 : HA.aroundStalkMap (coeffInclusion O (Set.empty_subset (atl Empty).boundary)) top.1 ≫
      HA.aroundStalkMap (coeffInclusion O hsub) top.1 = 𝟙 _ := by
    rw [← HA.aroundStalkMap_comp, hinj, HA.aroundStalkMap_id]
  change -((HA.aroundStalkMap (coeffInclusion O (Set.empty_subset (atl Empty).boundary))
      top.1).hom g) =
    (HA.aroundStalkMap (coeffInclusion O (Set.empty_subset (atl Empty).boundary)) top.1).hom g
    at s2
  have h2 := congrArg (HA.aroundStalkMap (coeffInclusion O hsub) top.1).hom s2
  have h3 := ConcreteCategory.congr_hom h1 g
  change (HA.aroundStalkMap (coeffInclusion O hsub) top.1).hom
    ((HA.aroundStalkMap (coeffInclusion O (Set.empty_subset (atl Empty).boundary)) top.1).hom g) =
      g at h3
  rw [map_neg, h3] at h2
  have h4 : (2 : ℚ) • g = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    exact neg_add_cancel g
  exact hg ((smul_eq_zero.1 h4).resolve_left two_ne_zero)

end Pt

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3
end

#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3.Half.not_virtualCycle_manifold
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3.Half.not_virtualCycle_boundaryTame
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3.Pt.not_virtualCycle_extension
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3.Pt.not_virtualCycle_orientedComparison
#print axioms ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Refute3.Pt.not_pairSequence
