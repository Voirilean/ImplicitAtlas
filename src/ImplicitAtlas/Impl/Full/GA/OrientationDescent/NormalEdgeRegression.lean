import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free

/-! Regression for the valid atlas in starry-sky-155 public note PRATLAS-ORI-counterexample.
One index, `X = [0,1]`, `d = 1`, chart `∅` is all of `X`, chart `{*}` is the middle
`(1/4, 3/4)`, which misses the boundary.  `NormalModel.edge` is the former impossible total encoding. -/

open Set ImplicitAtlas.Full.GA

noncomputable section

namespace NormalEdgeRegression

abbrev X : Type := ↥(Set.Icc (0:ℝ) 1)

def W : Set X := Subtype.val ⁻¹' Ioo (1/4 : ℝ) (3/4)

theorem isOpen_W : IsOpen W := isOpen_Ioo.preimage continuous_subtype_val

abbrev Z (J : Finset Unit) : Type := {x : X // ∀ a ∈ J, x ∈ W}

def lab : Labels.{0,0} Unit where
  Γ := fun _ => Unit
  E := fun _ => VFC.Rn 0
  ρ := fun _ => 1

theorem rn0 (a b : VFC.Rn 0) : a = b := by
  ext j
  exact j.elim0

theorem E_eq (K : Finset Unit) (a b : E lab K) : a = b := funext fun _ => rn0 _ _

theorem dimE_zero (I : Finset Unit) : dimE lab I = 0 := by
  simp [dimE, Labels.dim, lab, VFC.Rn]

def C : Charts.{0,0,0} lab where
  space := fun J => Z J
  act := fun _ _ x => x
  act_continuous := fun _ _ => continuous_id
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  coord := fun _ _ _ => (0 : VFC.Rn 0)
  continuous_coord := fun _ _ => continuous_const
  coord_act := fun _ _ _ _ => rn0 _ _
  foot := fun I J => {x : Z I | ∀ a ∈ J, x.val ∈ W}
  foot_open := by
    intro I J _
    show IsOpen {x : Z I | ∀ a ∈ J, x.val ∈ W}
    have h : IsOpen (⋂ a ∈ J, ((Subtype.val : Z I → X) ⁻¹' W)) :=
      isOpen_biInter_finset fun _ _ => isOpen_W.preimage continuous_subtype_val
    have he : {x : Z I | ∀ a ∈ J, x.val ∈ W} = ⋂ a ∈ J, ((Subtype.val : Z I → X) ⁻¹' W) := by
      ext x
      simp
    rw [he]
    exact h
  foot_act := fun _ _ _ _ _ h => h
  reg := fun _ => univ
  reg_act := fun _ _ _ _ => mem_univ _
  bd := fun J => {x : Z J | x.val.val = 0 ∨ x.val.val = 1}
  bd_closed := by
    intro J
    have hc : Continuous (fun x : Z J => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)
  bd_act := fun _ _ _ h => h

def fpt (I J : Finset Unit) (h : I ⊆ J) : ↥(extraZero C I J) ≃ₜ ↥(C.foot I J) where
  toFun y :=
    ⟨(⟨(y.val : Z J).val, fun a ha => (y.val : Z J).property a (h ha)⟩ : Z I),
      fun a ha => (y.val : Z J).property a ha⟩
  invFun z :=
    ⟨(⟨(z.val : Z I).val, z.property⟩ : Z J), fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥(extraZero C I J) → Z J))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val.comp (continuous_subtype_val : Continuous
      (Subtype.val : ↥(C.foot I J) → Z I))

def P : Footprints C where
  psi := fun I J h => fpt I J h
  cont := fun I J h => (fpt I J h).continuous
  opn := fun I J h => (fpt I J h).isOpenMap
  surj := fun I J h => (fpt I J h).surjective
  orbit := by
    intro I J h y z
    constructor
    · intro he
      exact ⟨1, rfl, congrArg Subtype.val ((fpt I J h).injective he)⟩
    · rintro ⟨g, -, hg⟩
      exact congrArg (fpt I J h) (Subtype.ext hg)
  equivariant := fun _ _ _ _ _ => rfl

theorem foot_iff (I J : Finset Unit) (y : Z J) (x : Z I) :
    Foot P I J y x ↔ I ⊆ J ∧ y.val = x.val := by
  constructor
  · rintro ⟨h, z, hz⟩
    refine ⟨h, ?_⟩
    have := congrArg (fun w : Z I => w.val) hz
    exact this
  · rintro ⟨h, hv⟩
    exact ⟨h, fun _ _ => rfl, Subtype.ext hv⟩

theorem compat : Compatible P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I x y
    refine (foot_iff I I y x).trans ⟨?_, ?_⟩
    · rintro ⟨-, h⟩
      exact Subtype.ext h.symm
    · rintro rfl
      exact ⟨Finset.Subset.refl _, rfl⟩
  · intro I J K hIJ hJK z x
    refine (foot_iff I K z x).trans ⟨?_, ?_⟩
    · rintro ⟨-, h⟩
      let y : Z J := ⟨(z : Z K).val, fun a ha => (z : Z K).property a (hJK ha)⟩
      exact ⟨y, (foot_iff J K z y).2 ⟨hJK, rfl⟩, (foot_iff I J y x).2 ⟨hIJ, h⟩⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨hIJ.trans hJK, ((foot_iff J K z y).1 h1).2.trans ((foot_iff I J y x).1 h2).2⟩
  · intro I J h y x _ a
    exact rn0 _ _
  · intro I
    exact eq_univ_of_forall fun x => (x : Z I).property
  · intro I J K _ _
    ext x
    constructor
    · rintro ⟨h1, h2⟩ a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact h1 a ha
      · exact h2 a ha
    · intro h
      exact ⟨fun a ha => h a (Finset.mem_union_left _ ha),
        fun a ha => h a (Finset.mem_union_right _ ha)⟩
  · intro I J K _ y x hf
    have hv := ((foot_iff I J y x).1 hf).2
    show (∀ a ∈ K, (x : Z I).val ∈ W) ↔ (∀ a ∈ K, (y : Z J).val ∈ W)
    rw [hv]
  · intro I J y x hf
    have hv := ((foot_iff I J y x).1 hf).2
    show ((y : Z J).val.val = 0 ∨ (y : Z J).val.val = 1) ↔
      ((x : Z I).val.val = 0 ∨ (x : Z I).val.val = 1)
    rw [hv]

def r1 (t : ℝ) : VFC.Rn 1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => t)

theorem r1_cont : Continuous r1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ => continuous_id)

theorem r1_eta (v : VFC.Rn 1) : r1 (v 0) = v := by
  ext i
  rw [Subsingleton.elim i 0]
  rfl

theorem ev_cont : Continuous (fun v : VFC.Rn 1 => v 0) :=
  (continuous_apply (0 : Fin 1)).comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous

def pos (J : Finset Unit) : Set ℝ := {t | 0 < t ∧ t < 1 ∧ ∀ a ∈ J, t ∈ Ioo (1/4 : ℝ) (3/4)}

theorem isOpen_pos (J : Finset Unit) : IsOpen (pos J) := by
  have he : pos J = Ioi 0 ∩ Iio 1 ∩ ⋂ a ∈ J, Ioo (1/4 : ℝ) (3/4) := by
    ext t
    simp only [pos, mem_setOf_eq, mem_inter_iff, mem_Ioi, mem_Iio, mem_iInter, and_assoc]
  rw [he]
  exact (isOpen_Ioi.inter isOpen_Iio).inter (isOpen_biInter_finset fun _ _ => isOpen_Ioo)

def mkZ (J : Finset Unit) (t : ℝ) (ht : t ∈ pos J) : Z J :=
  ⟨⟨t, ⟨ht.1.le, ht.2.1.le⟩⟩, fun a ha => ht.2.2 a ha⟩

theorem val_cont (J : Finset Unit) : Continuous (fun z : Z J => z.val.val) :=
  continuous_subtype_val.comp continuous_subtype_val

open Classical in
def intChart (I J : Finset Unit) (y : Z J) :
    PartialHomeomorph (Z J) (VFC.Rn 1 × E lab (J \ I)) where
  toFun z := (r1 z.val.val, fun _ => (0 : VFC.Rn 0))
  invFun p := if h : p.1 0 ∈ pos J then mkZ J (p.1 0) h else y
  source := {z | z.val.val ∈ pos J}
  target := {p | p.1 0 ∈ pos J}
  map_source' z hz := hz
  map_target' p hp := by
    show (dite (p.1 0 ∈ pos J) (fun h => mkZ J (p.1 0) h) (fun _ => y)).val.val ∈ pos J
    have hp' : p.1 0 ∈ pos J := hp
    rw [dif_pos hp']
    exact hp'
  left_inv' z hz := by
    have h : (r1 z.val.val) 0 ∈ pos J := hz
    show dite ((r1 z.val.val) 0 ∈ pos J) (fun h => mkZ J ((r1 z.val.val) 0) h) (fun _ => y) = z
    rw [dif_pos h]
    rfl
  right_inv' p hp := by
    show (r1 (dite (p.1 0 ∈ pos J) (fun h => mkZ J (p.1 0) h) (fun _ => y)).val.val,
      (fun _ => (0 : VFC.Rn 0) : E lab (J \ I))) = p
    have hp' : p.1 0 ∈ pos J := hp
    rw [dif_pos hp']
    exact Prod.ext (r1_eta p.1) (E_eq _ _ _)
  open_source := (isOpen_pos J).preimage (val_cont J)
  open_target := (isOpen_pos J).preimage (ev_cont.comp continuous_fst)
  continuousOn_toFun := ((r1_cont.comp (val_cont J)).prod_mk continuous_const).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have he : Set.restrict {p : VFC.Rn 1 × E lab (J \ I) | p.1 0 ∈ pos J}
        (fun p => if h : p.1 0 ∈ pos J then mkZ J (p.1 0) h else y) =
        fun p => mkZ J (p.val.1 0) p.property := by
      funext p
      exact dif_pos p.property
    rw [he]
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact ev_cont.comp (continuous_fst.comp continuous_subtype_val)

open Classical in
def bdChart (I J : Finset Unit) (hJ : J = ∅) (y : Z J) (σ : ℝ → ℝ) (hc : Continuous σ)
    (hinv : ∀ t, σ (σ t) = t) (hmem : ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ Icc (0:ℝ) 1) :
    PartialHomeomorph (Z J) ((Set.Ici (0:ℝ) × VFC.Rn 0) × E lab (J \ I)) := by
  have free : ∀ x : X, ∀ a ∈ J, x ∈ W := by
    intro x a ha
    rw [hJ] at ha
    exact absurd ha (Finset.not_mem_empty a)
  have low : ∀ p : (Set.Ici (0:ℝ) × VFC.Rn 0) × E lab (J \ I), p.1.1.val < 1/2 →
      p.1.1.val ∈ Icc (0:ℝ) 1 := fun p h => ⟨p.1.1.property, by linarith⟩
  let inv : (Set.Ici (0:ℝ) × VFC.Rn 0) × E lab (J \ I) → Z J := fun p =>
    if h : p.1.1.val < 1/2 then ⟨⟨σ p.1.1.val, hmem _ (low p h)⟩, free _⟩ else y
  have hinv_pos : ∀ p (h : p.1.1.val < 1/2),
      inv p = ⟨⟨σ p.1.1.val, hmem _ (low p h)⟩, free _⟩ := fun p h => dif_pos h
  have hsrc : IsOpen {z : Z J | σ z.val.val < 1/2} :=
    isOpen_lt (hc.comp (val_cont J)) continuous_const
  have hpc : Continuous (fun p : (Set.Ici (0:ℝ) × VFC.Rn 0) × E lab (J \ I) => p.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  exact
  { toFun := fun z => ((⟨σ z.val.val, (hmem _ z.val.property).1⟩, (0 : VFC.Rn 0)),
      fun _ => (0 : VFC.Rn 0))
    invFun := inv
    source := {z | σ z.val.val < 1/2}
    target := {p | p.1.1.val < 1/2}
    map_source' := fun z hz => hz
    map_target' := by
      intro p hp
      show σ (inv p).val.val < 1/2
      rw [hinv_pos p hp]
      show σ (σ p.1.1.val) < 1/2
      rw [hinv]
      exact hp
    left_inv' := by
      intro z hz
      have h : σ z.val.val < 1/2 := hz
      refine (hinv_pos _ h).trans ?_
      exact Subtype.ext (Subtype.ext (hinv _))
    right_inv' := by
      intro p hp
      refine Prod.ext (Prod.ext (Subtype.ext ?_) (rn0 _ _)) (E_eq _ _ _)
      show σ (inv p).val.val = p.1.1.val
      rw [hinv_pos p hp]
      exact hinv _
    open_source := hsrc
    open_target := isOpen_lt hpc continuous_const
    continuousOn_toFun := by
      refine Continuous.continuousOn ?_
      refine Continuous.prod_mk (Continuous.prod_mk ?_ continuous_const) continuous_const
      exact Continuous.subtype_mk (hc.comp (val_cont J)) _
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_restrict]
      have he : Set.restrict {p : (Set.Ici (0:ℝ) × VFC.Rn 0) × E lab (J \ I) | p.1.1.val < 1/2} inv =
          fun p => ⟨⟨σ p.val.1.1.val, hmem _ (low p.val p.property)⟩, free _⟩ := by
        funext p
        exact hinv_pos p.val p.property
      rw [he]
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact hc.comp (hpc.comp continuous_subtype_val) }

theorem projection (I J : Finset Unit) (y : Z J) : LocalProjection C 1 I J y := by
  have h01 : y.val.val ∈ Icc (0:ℝ) 1 := y.val.property
  by_cases h0 : y.val.val = 0
  · have hJ : J = ∅ := by
      refine Finset.eq_empty_of_forall_not_mem fun a ha => ?_
      have hw : y.val.val ∈ Ioo (1/4 : ℝ) (3/4) := y.property a ha
      rw [h0] at hw
      exact absurd hw.1 (by norm_num)
    right
    refine ⟨0, by simp [dimE_zero], bdChart I J hJ y id continuous_id (fun _ => rfl)
      (fun _ h => h), ?_, Or.inl h0, ?_⟩
    · show y.val.val < 1/2
      rw [h0]
      norm_num
    · intro z hz
      refine ⟨E_eq _ _ _, ?_⟩
      have hz' : z.val.val < 1/2 := hz
      show (z.val.val = 0 ∨ z.val.val = 1) ↔ z.val.val = 0
      constructor
      · rintro (h | h)
        · exact h
        · exfalso
          linarith
      · exact Or.inl
  · by_cases h1 : y.val.val = 1
    · have hJ : J = ∅ := by
        refine Finset.eq_empty_of_forall_not_mem fun a ha => ?_
        have hw : y.val.val ∈ Ioo (1/4 : ℝ) (3/4) := y.property a ha
        rw [h1] at hw
        exact absurd hw.2 (by norm_num)
      right
      refine ⟨0, by simp [dimE_zero], bdChart I J hJ y (fun t => 1 - t)
        (continuous_const.sub continuous_id) (fun t => by ring)
        (fun t h => show 1 - t ∈ Icc (0:ℝ) 1 from ⟨by linarith [h.2], by linarith [h.1]⟩),
        ?_, Or.inr h1, ?_⟩
      · show 1 - y.val.val < 1/2
        rw [h1]
        norm_num
      · intro z hz
        refine ⟨E_eq _ _ _, ?_⟩
        have hz' : 1 - z.val.val < 1/2 := hz
        show (z.val.val = 0 ∨ z.val.val = 1) ↔ 1 - z.val.val = 0
        constructor
        · rintro (h | h)
          · exfalso
            linarith
          · linarith
        · intro h
          exact Or.inr (by linarith)
    · have hy : y.val.val ∈ pos J :=
        ⟨lt_of_le_of_ne h01.1 (Ne.symm h0), lt_of_le_of_ne h01.2 h1,
          fun a ha => y.property a ha⟩
      left
      refine ⟨1, by simp [dimE_zero], intChart I J y, hy, ?_⟩
      intro z hz
      have hz' : z.val.val ∈ pos J := hz
      refine ⟨E_eq _ _ _, ?_⟩
      show ¬ (z.val.val = 0 ∨ z.val.val = 1)
      rintro (h | h)
      · exact absurd hz'.1 (by rw [h]; exact lt_irrefl _)
      · exact absurd hz'.2.1 (by rw [h]; exact lt_irrefl _)

def A : Atlas X Unit 1 where
  lab := lab
  charts := C
  transitions := P
  base :=
    { toFun := fun x => (⟨x, fun a ha => absurd ha (Finset.not_mem_empty a)⟩ : Z ∅)
      invFun := fun y => (y : Z ∅).val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  compatible := compat
  reg_open := fun _ => isOpen_univ
  lifts := by
    intro I J h y x _ _
    exact ⟨mem_univ _, projection I J y, fun _ _ _ => funext fun _ => rfl⟩
  covering := by
    intro x
    let y : Z ∅ := ⟨x, fun a ha => absurd ha (Finset.not_mem_empty a)⟩
    exact ⟨∅, y, mem_univ _, (foot_iff ∅ ∅ y y).2 ⟨Finset.Subset.refl _, rfl⟩⟩

def mid (J : Finset Unit) : Z J :=
  ⟨⟨1/2, by norm_num, by norm_num⟩, fun _ _ => show (1/2 : ℝ) ∈ Ioo (1/4 : ℝ) (3/4) by
    constructor <;> norm_num⟩

def left0 : Z ∅ :=
  ⟨⟨0, le_refl _, zero_le_one⟩, fun a ha => absurd ha (Finset.not_mem_empty a)⟩

open Classical in
/-- The normal product for the original interval/subinterval atlas is the actual
open inclusion of the higher chart. All added coordinates have dimension zero. -/
def normalChart (I J : Finset Unit) (h : I ⊆ J) (z : A.Regular J) :
    PartialHomeomorph (A.Regular J) (A.Regular I × E lab (J \ I)) := by
  let T : Set (A.Regular I × E lab (J \ I)) := {p | ∀ a ∈ J, p.1.val.val ∈ W}
  let f : A.Regular J → A.Regular I × E lab (J \ I) :=
    fun w => (⟨⟨w.val.val, fun a ha => w.val.property a (h ha)⟩, mem_univ _⟩, 0)
  let g : A.Regular I × E lab (J \ I) → A.Regular J :=
    fun p => if hp : p ∈ T then ⟨⟨p.1.val.val, hp⟩, mem_univ _⟩ else z
  have hg (p : A.Regular I × E lab (J \ I)) (hp : p ∈ T) :
      g p = ⟨⟨p.1.val.val, hp⟩, mem_univ _⟩ := dif_pos hp
  have hf : ∀ w, f w ∈ T := fun w => w.val.property
  have hT : IsOpen T := by
    have ht : T = ⋂ a ∈ J, (fun p : A.Regular I × E lab (J \ I) => p.1.val.val) ⁻¹' W := by
      ext p
      simp [T]
    rw [ht]
    exact isOpen_biInter_finset fun _ _ => isOpen_W.preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  exact
    { toFun := f
      invFun := g
      source := univ
      target := T
      map_source' := fun w _ => hf w
      map_target' := fun _ _ => mem_univ _
      left_inv' := by intro w _; rw [hg _ (hf w)]; rfl
      right_inv' := by
        intro p hp
        rw [hg p hp]
        exact Prod.ext (Subtype.ext (Subtype.ext rfl)) (E_eq _ _ _)
      open_source := isOpen_univ
      open_target := hT
      continuousOn_toFun := by
        refine Continuous.continuousOn ?_
        exact (Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _) _).prod_mk continuous_const
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        have hG : T.restrict g = fun p => ⟨⟨p.val.1.val.val, p.property⟩, mem_univ _⟩ :=
          funext fun p => hg p.val p.property
        rw [hG]
        exact Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (continuous_fst.comp continuous_subtype_val))) _) _ }

def actualNormalModel (I J : Finset Unit) (h : I ⊆ J)
    (y : A.Regular I) (z : A.Regular J)
    (p : Foot A.transitions I J z.val y.val) : NormalModel A I J y z where
  projection := (A.lifts I J h z.val y.val p y.property).2.1
  chart := normalChart I J h z
  atSource := mem_univ _
  atPoint := by
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact ((foot_iff I J z.val y.val).mp p).2
    · exact E_eq _ _ _
  normal := fun _ _ => E_eq _ _ _
  slice := by
    intro w _ _
    exact (foot_iff I J w.val ((normalChart I J h z w).1.val)).2 ⟨h,rfl⟩
  boundary := by intro w hw; rfl

/-- Every footprint in the formerly impossible atlas has an actual corrected normal model. -/
theorem allModelsExist :
    ∀ (I J : Finset Unit), I ⊆ J → ∀ (y : A.Regular I) (z : A.Regular J),
      Foot A.transitions I J z.val y.val → Nonempty (NormalModel A I J y z) :=
  fun I J h y z p => ⟨actualNormalModel I J h y z p⟩

def middleModel :
    NormalModel A ∅ {()} ⟨mid ∅, mem_univ _⟩ ⟨mid {()}, mem_univ _⟩ :=
  actualNormalModel ∅ {()} (Finset.empty_subset _) _ _
    ((foot_iff ∅ {()} (mid {()}) (mid ∅)).2 ⟨Finset.empty_subset _, rfl⟩)

/-- Retain the actual negative control independently of the corrected NormalModel. -/
theorem noAmbientEdge :
    ¬ Nonempty (PartialHomeomorph (BoundaryRegular A {()})
      (BoundaryRegular A ∅ × E A.lab ({()} \ ∅))) := by
  rintro ⟨c⟩
  let b : BoundaryRegular A ∅ := ⟨⟨left0, mem_univ _⟩, Or.inl rfl⟩
  have w : BoundaryRegular A {()} := c.symm (b, 0)
  have hbd : (w.val.val : Z {()}).val.val = 0 ∨ (w.val.val : Z {()}).val.val = 1 := w.property
  have hW : (w.val.val : Z {()}).val.val ∈ Ioo (1/4 : ℝ) (3/4) :=
    (w.val.val : Z {()}).property () (Finset.mem_singleton_self _)
  rcases hbd with h0 | h1
  · rw [h0] at hW
    exact absurd hW.1 (by norm_num)
  · rw [h1] at hW
    exact absurd hW.2 (by norm_num)

/-- Nevertheless the genuine local edge is well-defined: source and target are both empty. -/
theorem middleEdgeEmpty :
    IsEmpty ↥middleModel.edgeSourceSet ∧ IsEmpty ↥middleModel.edgeTargetSet := by
  have hs : IsEmpty ↥middleModel.edgeSourceSet := ⟨fun w => by
    have b := w.val.property
    have hW := (w.val.val.val : Z {()}).property () (Finset.mem_singleton_self ())
    change (w.val.val.val : Z {()}).val.val ∈ Ioo (1/4 : ℝ) (3/4) at hW
    change (w.val.val.val : Z {()}).val.val = 0 ∨ (w.val.val.val : Z {()}).val.val = 1 at b
    rcases b with h0 | h1
    · rw [h0] at hW
      exact absurd hW.1 (by norm_num)
    · rw [h1] at hW
      exact absurd hW.2 (by norm_num)⟩
  exact ⟨hs, ⟨fun v => hs.false (middleModel.edgeHomeomorph.symm v)⟩⟩

def boundaryModel :
    NormalModel A ∅ ∅ ⟨left0, mem_univ _⟩ ⟨left0, mem_univ _⟩ :=
  actualNormalModel ∅ ∅ (Finset.Subset.refl _) _ _
    ((foot_iff ∅ ∅ left0 left0).2 ⟨Finset.Subset.refl _, rfl⟩)

def leftBoundary : BoundaryRegular A ∅ := ⟨⟨left0, mem_univ _⟩, Or.inl rfl⟩

/-- Nonempty boundary positive regression: actual local edge at the endpoint,
with both domain membership and the actual coordinate value retained. -/
theorem actualLeftEdge :
    let c := boundaryModel
    leftBoundary ∈ (c.edgeAt (Or.inl rfl)).source ∧
      (c.edgeAt (Or.inl rfl)) leftBoundary = (leftBoundary, 0) := by
  dsimp only
  have h : leftBoundary ∈ (boundaryModel.edgeAt (Or.inl rfl)).source :=
    (boundaryModel.edgeAtSource (Or.inl rfl) _).2 boundaryModel.atSource
  refine ⟨h, ?_⟩
  have he := (boundaryModel.edgeAtEq (Or.inl rfl) _ h).trans boundaryModel.atPoint
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst he)
  · change ((boundaryModel.edgeAt (Or.inl rfl)) leftBoundary).2 = 0
    exact congrArg Prod.snd he

end NormalEdgeRegression
end
