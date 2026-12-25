import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Basic

/-!
# Local structure of the five spaces of the two-chart cone

Each of the five spaces is locally a retract of an open subset of a Euclidean space of
dimension at most `(pairShift A + 1).toNat`: the four outer spaces through charts, the
deformation to the normal cone through reflections of the interval parameter.
-/

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.PhaseOne Module
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf

set_option maxHeartbeats 1000000

section General

variable (n : ℕ) {P : Type} [TopologicalSpace P]

/-- Every point has an open neighbourhood which is a retract of an open subset of `ℝ^n`. -/
def Loc (n : ℕ) (P : Type) [TopologicalSpace P] : Prop :=
  ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ PairVanish.Good n U

theorem good_of_retract (U : Set P) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E ≤ n) (W : Set E) (hW : IsOpen W)
    (i : C(U, W)) (r : C(W, U)) (h : r.comp i = ContinuousMap.id U) : PairVanish.Good n U := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      finrank ℝ (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  let L := ContinuousLinearEquiv.ofFinrankEq hd
  refine ⟨L ⁻¹' (W ×ˢ Set.univ),
    ⟨fun u => ⟨L.symm ((i u).1, 0), by simp⟩, ?_⟩,
    ⟨fun w => r ⟨(L w.1).1, w.2.1⟩, ?_⟩, (hW.prod isOpen_univ).preimage L.continuous, ?_⟩
  · exact Continuous.subtype_mk (L.symm.continuous.comp
      ((continuous_subtype_val.comp i.continuous).prod_mk continuous_const)) _
  · exact r.continuous.comp (Continuous.subtype_mk
      (continuous_fst.comp (L.continuous.comp continuous_subtype_val)) _)
  · ext1 u
    have e : r (i u) = u := DFunLike.congr_fun h u
    show r ⟨(L (L.symm ((i u).1, 0))).1, _⟩ = u
    have e2 : (⟨(L (L.symm ((i u).1, 0))).1, by simp⟩ : W) = i u :=
      Subtype.ext (by simp)
    rw [e2, e]

theorem good_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : PartialHomeomorph P E) (p : P) (hp : p ∈ f.source) (hE : finrank ℝ E ≤ n) :
    ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ PairVanish.Good n U := by
  refine ⟨f.source, f.open_source, hp, good_of_retract n f.source E hE f.target f.open_target
    ⟨fun u => ⟨f u.1, f.map_source u.2⟩, ?_⟩ ⟨fun w => ⟨f.symm w.1, f.map_target w.2⟩, ?_⟩ ?_⟩
  · exact Continuous.subtype_mk f.continuousOn.restrict _
  · exact Continuous.subtype_mk f.continuousOn_symm.restrict _
  · ext1 u
    exact Subtype.ext (f.left_inv u.2)

end General

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- A uniform bound for the local dimensions. -/
def nbound : ℕ := (pairShift A + 1).toNat

theorem finrank_obs_self (k : Bool → ℕ) (I : Finset Bool) : finrank ℝ (Obs k (I \ I)) = 0 := by
  haveI : IsEmpty ↥(I \ I) := ⟨fun a =>
    (Finset.mem_sdiff.1 a.2).2 (Finset.mem_sdiff.1 a.2).1⟩
  rw [finrank_pi_fintype]
  exact Finset.sum_of_isEmpty _

theorem chart (h : Proto A) (I : Finset Bool) (hI : I.Nonempty) (y : A.charts.space I) :
    ∃ (m : ℕ) (e : PartialHomeomorph (A.charts.space I) (VFC.Rn m × Obs A.charts.dim (I \ I))),
      (m : ℤ) = d + ∑ a ∈ I, (A.charts.dim a : ℤ) ∧ y ∈ e.source := by
  have hf : Foot A.charts A.transitions I I y y := (A.valid.1.1 I y y).2 rfl
  have hr : y ∈ A.charts.reg I := by
    rw [h.2 I hI]
    trivial
  obtain ⟨-, m, hm, e, he, -⟩ := A.valid.2.2.1 I I y y hf hr
  exact ⟨m, e, hm, he⟩

theorem adapted (h : Proto A) (i j : Bool) (hij : (!i) = j) (z : A.charts.space Finset.univ)
    (hz : pairCoord A j z = 0) :
    ∃ (m : ℕ) (e : PartialHomeomorph (A.charts.space Finset.univ)
        (VFC.Rn m × VFC.Rn (A.charts.dim j))),
      (m : ℤ) = d + (A.charts.dim i : ℤ) ∧ z ∈ e.source ∧
        ∀ w ∈ e.source, (e w).2 = pairCoord A j w := by
  subst hij
  have hf := pairLeg_foot A i ⟨z, hz⟩
  have hr : pairLeg A i ⟨z, hz⟩ ∈ A.charts.reg {i} := by
    rw [h.2 {i} (Finset.singleton_nonempty i)]
    trivial
  obtain ⟨-, m, hm, e, he, hc⟩ := A.valid.2.2.1 {i} Finset.univ z _ hf hr
  let a0 : ↥(Finset.univ \ {i} : Finset Bool) := ⟨!i, by simp⟩
  letI : Unique ↥(Finset.univ \ {i} : Finset Bool) :=
    { default := a0
      uniq := fun a => Subtype.ext (by
        have := (Finset.mem_sdiff.1 a.2).2
        rw [Finset.mem_singleton] at this
        exact Bool.eq_not_of_ne this) }
  let E := Homeomorph.piUnique (fun a : ↥(Finset.univ \ {i} : Finset Bool) =>
    VFC.Rn (A.charts.dim a.1))
  refine ⟨m, e.trans ((Homeomorph.refl (VFC.Rn m)).prodCongr E).toPartialHomeomorph, ?_, ?_, ?_⟩
  · simpa using hm
  · exact ⟨he, Set.mem_univ _⟩
  · intro w hw
    exact hc w hw.1 a0

/-! ## The four outer spaces -/

theorem loc_One (h : Proto A) : Loc (nbound A)
    (↥{z | pairCoord A true z = 0} × VFC.Rn (A.charts.dim true)) := by
  intro p
  obtain ⟨m, e, hm, he⟩ := chart A h {false} (Finset.singleton_nonempty _) (pairLeg A false p.1)
  haveI : Nonempty ↥{z | pairCoord A true z = 0} := ⟨p.1⟩
  have ho : Topology.IsOpenEmbedding (fun z : ↥{z | pairCoord A true z = 0} => pairLeg A false z) :=
    pairLeg_open A false
  let f := ((ho.toPartialHomeomorph _).trans e).prod
    (PartialHomeomorph.refl (VFC.Rn (A.charts.dim true)))
  refine good_chart _ f p ⟨⟨by simp, he⟩, Set.mem_univ _⟩ ?_
  rw [finrank_prod, finrank_prod, finrank_obs_self, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  rw [Finset.sum_singleton] at hm
  unfold nbound pairShift
  omega

theorem loc_Zero (h : Proto A) : Loc (nbound A)
    (VFC.Rn (A.charts.dim false) × ↥{z | pairCoord A false z = 0}) := by
  intro p
  obtain ⟨m, e, hm, he⟩ := chart A h {true} (Finset.singleton_nonempty _) (pairLeg A true p.2)
  haveI : Nonempty ↥{z | pairCoord A false z = 0} := ⟨p.2⟩
  have ho : Topology.IsOpenEmbedding (fun z : ↥{z | pairCoord A false z = 0} => pairLeg A true z) :=
    pairLeg_open A true
  let f := (PartialHomeomorph.refl (VFC.Rn (A.charts.dim false))).prod
    ((ho.toPartialHomeomorph _).trans e)
  refine good_chart _ f p ⟨Set.mem_univ _, ⟨by simp, he⟩⟩ ?_
  rw [finrank_prod, finrank_prod, finrank_obs_self, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  rw [Finset.sum_singleton] at hm
  unfold nbound pairShift
  omega

theorem loc_Left (h : Proto A) : Loc (nbound A)
    (A.charts.space {false} × VFC.Rn (A.charts.dim true)) := by
  intro p
  obtain ⟨m, e, hm, he⟩ := chart A h {false} (Finset.singleton_nonempty _) p.1
  let f := e.prod (PartialHomeomorph.refl (VFC.Rn (A.charts.dim true)))
  refine good_chart _ f p ⟨he, Set.mem_univ _⟩ ?_
  rw [finrank_prod, finrank_prod, finrank_obs_self, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  rw [Finset.sum_singleton] at hm
  unfold nbound pairShift
  omega

theorem loc_Right (h : Proto A) : Loc (nbound A)
    (VFC.Rn (A.charts.dim false) × A.charts.space {true}) := by
  intro p
  obtain ⟨m, e, hm, he⟩ := chart A h {true} (Finset.singleton_nonempty _) p.2
  let f := (PartialHomeomorph.refl (VFC.Rn (A.charts.dim false))).prod e
  refine good_chart _ f p ⟨Set.mem_univ _, he⟩ ?_
  rw [finrank_prod, finrank_prod, finrank_obs_self, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]
  rw [Finset.sum_singleton] at hm
  unfold nbound pairShift
  omega

/-! ## The deformation to the normal cone -/

abbrev Mid : Type := ↥(doubleDeformation (pairCoord A false) (pairCoord A true))

theorem mid_interior (h : Proto A) (p : Mid A) (h0 : 0 < (p.1.2.1 : ℝ))
    (h1 : (p.1.2.1 : ℝ) < 1) :
    ∃ U : Set (Mid A), IsOpen U ∧ p ∈ U ∧ PairVanish.Good (nbound A) U := by
  obtain ⟨m, e, hm, he⟩ := chart A h Finset.univ Finset.univ_nonempty p.1.2.2
  let U : Set (Mid A) := {q | 0 < (q.1.2.1 : ℝ) ∧ (q.1.2.1 : ℝ) < 1 ∧ q.1.2.2 ∈ e.source}
  have ct : Continuous (fun q : Mid A => (q.1.2.1 : ℝ)) := by fun_prop
  have cz : Continuous (fun q : Mid A => q.1.2.2) := by fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const ct).inter
    ((isOpen_lt ct continuous_const).inter (e.open_source.preimage cz))
  let W : Set ((VFC.Rn m × Obs A.charts.dim (Finset.univ \ Finset.univ)) × ℝ) :=
    {w | 0 < w.2 ∧ w.2 < 1 ∧ w.1 ∈ e.target}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (e.open_target.preimage continuous_fst))
  let i : C(U, W) := ⟨fun q => ⟨(e q.1.1.2.2, (q.1.1.2.1 : ℝ)), q.2.1, q.2.2.1,
      e.map_source q.2.2.2⟩, Continuous.subtype_mk
    ((e.continuousOn.comp_continuous (cz.comp continuous_subtype_val) fun q => q.2.2.2).prod_mk
      (ct.comp continuous_subtype_val)) _⟩
  have cz' : Continuous (fun w : W => e.symm w.1.1) :=
    e.continuousOn_symm.comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun w => w.2.2.2
  have cs : Continuous (fun w : W => w.1.2) := continuous_snd.comp continuous_subtype_val
  let u : W → VFC.Rn (A.charts.dim false) := fun w => (w.1.2)⁻¹ • pairCoord A false (e.symm w.1.1)
  let v : W → VFC.Rn (A.charts.dim true) := fun w =>
    (1 - w.1.2)⁻¹ • pairCoord A true (e.symm w.1.1)
  have cu : Continuous u := (cs.inv₀ fun w => w.2.1.ne').smul
    ((pairCoord A false).continuous.comp cz')
  have cv : Continuous v := ((continuous_const.sub cs).inv₀ fun w => (sub_pos.2 w.2.2.1).ne').smul
    ((pairCoord A true).continuous.comp cz')
  have hmem : ∀ w : W, ((u w, v w), (⟨w.1.2, w.2.1.le, w.2.2.1.le⟩ : unitInterval),
      e.symm w.1.1) ∈ doubleDeformation (pairCoord A false) (pairCoord A true) := fun w =>
    ⟨(smul_inv_smul₀ w.2.1.ne' _).symm, (smul_inv_smul₀ (sub_pos.2 w.2.2.1).ne' _).symm⟩
  let r : C(W, U) := ⟨fun w => ⟨⟨_, hmem w⟩, w.2.1, w.2.2.1, e.map_target w.2.2.2⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      ((cu.prod_mk cv).prod_mk ((cs.subtype_mk _).prod_mk cz')) _) _⟩
  refine ⟨U, hU, ⟨h0, h1, he⟩, good_of_retract _ U _ ?_ W hW i r ?_⟩
  · rw [finrank_prod, finrank_prod, finrank_obs_self, finrank_euclideanSpace_fin, finrank_self]
    rw [Fintype.sum_bool] at hm
    unfold nbound pairShift
    omega
  · ext1 q
    have ez : e.symm (e q.1.1.2.2) = q.1.1.2.2 := e.left_inv q.2.2.2
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Subtype.ext rfl) ez)
    · show ((q.1.1.2.1 : ℝ))⁻¹ • pairCoord A false (e.symm (e q.1.1.2.2)) = q.1.1.1.1
      rw [ez, q.1.2.1, inv_smul_smul₀ q.2.1.ne']
    · show (1 - (q.1.1.2.1 : ℝ))⁻¹ • pairCoord A true (e.symm (e q.1.1.2.2)) = q.1.1.1.2
      rw [ez, q.1.2.2, inv_smul_smul₀ (sub_pos.2 q.2.2.1).ne']

theorem mid_one (h : Proto A) (p : Mid A) (hp : (p.1.2.1 : ℝ) = 1) :
    ∃ U : Set (Mid A), IsOpen U ∧ p ∈ U ∧ PairVanish.Good (nbound A) U := by
  have hz : pairCoord A true p.1.2.2 = 0 := by
    rw [p.2.2, hp, sub_self, zero_smul]
  obtain ⟨m, e, hm, he, hc⟩ := adapted A h false true rfl p.1.2.2 hz
  let U : Set (Mid A) := {q | 0 < (q.1.2.1 : ℝ) ∧ q.1.2.2 ∈ e.source}
  have ct : Continuous (fun q : Mid A => (q.1.2.1 : ℝ)) := by fun_prop
  have cz : Continuous (fun q : Mid A => q.1.2.2) := by fun_prop
  have cv0 : Continuous (fun q : Mid A => q.1.1.2) := by fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const ct).inter (e.open_source.preimage cz)
  let g : (VFC.Rn m × VFC.Rn (A.charts.dim true)) × ℝ → VFC.Rn m × VFC.Rn (A.charts.dim true) :=
    fun w => (w.1.1, (1 - min w.2 (2 - w.2)) • w.1.2)
  have cg : Continuous g := by fun_prop
  let W : Set ((VFC.Rn m × VFC.Rn (A.charts.dim true)) × ℝ) :=
    {w | 0 < w.2 ∧ w.2 < 2 ∧ g w ∈ e.target}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (e.open_target.preimage cg))
  have key : ∀ q : U, g (((e q.1.1.2.2).1, q.1.1.1.2), (q.1.1.2.1 : ℝ)) = e q.1.1.2.2 := by
    intro q
    have ht : (q.1.1.2.1 : ℝ) ≤ 1 := q.1.1.2.1.2.2
    have em : min (q.1.1.2.1 : ℝ) (2 - (q.1.1.2.1 : ℝ)) = (q.1.1.2.1 : ℝ) :=
      min_eq_left (by linarith)
    refine Prod.ext rfl ?_
    show (1 - min (q.1.1.2.1 : ℝ) (2 - (q.1.1.2.1 : ℝ))) • q.1.1.1.2 = (e q.1.1.2.2).2
    rw [em, hc _ q.2.2, q.1.2.2]
  let i : C(U, W) := ⟨fun q => ⟨(((e q.1.1.2.2).1, q.1.1.1.2), (q.1.1.2.1 : ℝ)), q.2.1,
      (q.1.1.2.1.2.2).trans_lt one_lt_two, by
        change g _ ∈ e.target
        rw [key]
        exact e.map_source q.2.2⟩, Continuous.subtype_mk
    (((continuous_fst.comp (e.continuousOn.comp_continuous (cz.comp continuous_subtype_val)
      fun q => q.2.2)).prod_mk (cv0.comp continuous_subtype_val)).prod_mk
      (ct.comp continuous_subtype_val)) _⟩
  have cz' : Continuous (fun w : W => e.symm (g w.1)) :=
    e.continuousOn_symm.comp_continuous (cg.comp continuous_subtype_val) fun w => w.2.2.2
  let t : W → ℝ := fun w => min w.1.2 (2 - w.1.2)
  have ct' : Continuous t := by fun_prop
  have tpos : ∀ w : W, 0 < t w := fun w => lt_min w.2.1 (sub_pos.2 w.2.2.1)
  have tle : ∀ w : W, t w ≤ 1 := fun w => by
    have h1 := min_le_left w.1.2 (2 - w.1.2)
    have h2 := min_le_right w.1.2 (2 - w.1.2)
    show min w.1.2 (2 - w.1.2) ≤ 1
    linarith
  let u : W → VFC.Rn (A.charts.dim false) := fun w => (t w)⁻¹ • pairCoord A false (e.symm (g w.1))
  have cu : Continuous u := (ct'.inv₀ fun w => (tpos w).ne').smul
    ((pairCoord A false).continuous.comp cz')
  have cv : Continuous (fun w : W => w.1.1.2) := by fun_prop
  have hmem : ∀ w : W, ((u w, w.1.1.2), (⟨t w, (tpos w).le, tle w⟩ : unitInterval),
      e.symm (g w.1)) ∈ doubleDeformation (pairCoord A false) (pairCoord A true) := fun w => by
    refine ⟨(smul_inv_smul₀ (tpos w).ne' _).symm, ?_⟩
    have hs : e.symm (g w.1) ∈ e.source := e.map_target w.2.2.2
    show pairCoord A true (e.symm (g w.1)) = (1 - t w) • w.1.1.2
    rw [← hc _ hs, e.right_inv w.2.2.2]
  let r : C(W, U) := ⟨fun w => ⟨⟨_, hmem w⟩, tpos w, e.map_target w.2.2.2⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      ((cu.prod_mk cv).prod_mk ((ct'.subtype_mk _).prod_mk cz')) _) _⟩
  refine ⟨U, hU, ⟨by rw [hp]; exact one_pos, he⟩, good_of_retract _ U _ ?_ W hW i r ?_⟩
  · rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_self]
    unfold nbound pairShift
    omega
  · ext1 q
    have ez : e.symm (g (((e q.1.1.2.2).1, q.1.1.1.2), (q.1.1.2.1 : ℝ))) = q.1.1.2.2 := by
      rw [key]
      exact e.left_inv q.2.2
    have em : min (q.1.1.2.1 : ℝ) (2 - (q.1.1.2.1 : ℝ)) = (q.1.1.2.1 : ℝ) :=
      min_eq_left (by
        have : (q.1.1.2.1 : ℝ) ≤ 1 := q.1.1.2.1.2.2
        linarith)
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Subtype.ext em) ez)
    show (min (q.1.1.2.1 : ℝ) (2 - (q.1.1.2.1 : ℝ)))⁻¹ • pairCoord A false
      (e.symm (g (((e q.1.1.2.2).1, q.1.1.1.2), (q.1.1.2.1 : ℝ)))) = q.1.1.1.1
    rw [ez, em, q.1.2.1, inv_smul_smul₀ q.2.1.ne']

theorem mid_zero (h : Proto A) (p : Mid A) (hp : (p.1.2.1 : ℝ) = 0) :
    ∃ U : Set (Mid A), IsOpen U ∧ p ∈ U ∧ PairVanish.Good (nbound A) U := by
  have hz : pairCoord A false p.1.2.2 = 0 := by
    rw [p.2.1, hp, zero_smul]
  obtain ⟨m, e, hm, he, hc⟩ := adapted A h true false rfl p.1.2.2 hz
  let U : Set (Mid A) := {q | (q.1.2.1 : ℝ) < 1 ∧ q.1.2.2 ∈ e.source}
  have ct : Continuous (fun q : Mid A => (q.1.2.1 : ℝ)) := by fun_prop
  have cz : Continuous (fun q : Mid A => q.1.2.2) := by fun_prop
  have cu0 : Continuous (fun q : Mid A => q.1.1.1) := by fun_prop
  have hU : IsOpen U := (isOpen_lt ct continuous_const).inter (e.open_source.preimage cz)
  let g : (VFC.Rn m × VFC.Rn (A.charts.dim false)) × ℝ → VFC.Rn m × VFC.Rn (A.charts.dim false) :=
    fun w => (w.1.1, |w.2| • w.1.2)
  have cg : Continuous g := by fun_prop
  let W : Set ((VFC.Rn m × VFC.Rn (A.charts.dim false)) × ℝ) :=
    {w | -1 < w.2 ∧ w.2 < 1 ∧ g w ∈ e.target}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (e.open_target.preimage cg))
  have key : ∀ q : U, g (((e q.1.1.2.2).1, q.1.1.1.1), (q.1.1.2.1 : ℝ)) = e q.1.1.2.2 := by
    intro q
    refine Prod.ext rfl ?_
    show |(q.1.1.2.1 : ℝ)| • q.1.1.1.1 = (e q.1.1.2.2).2
    rw [abs_of_nonneg q.1.1.2.1.2.1, hc _ q.2.2, q.1.2.1]
  let i : C(U, W) := ⟨fun q => ⟨(((e q.1.1.2.2).1, q.1.1.1.1), (q.1.1.2.1 : ℝ)),
      neg_one_lt_zero.trans_le q.1.1.2.1.2.1, q.2.1, by
        change g _ ∈ e.target
        rw [key]
        exact e.map_source q.2.2⟩, Continuous.subtype_mk
    (((continuous_fst.comp (e.continuousOn.comp_continuous (cz.comp continuous_subtype_val)
      fun q => q.2.2)).prod_mk (cu0.comp continuous_subtype_val)).prod_mk
      (ct.comp continuous_subtype_val)) _⟩
  have cz' : Continuous (fun w : W => e.symm (g w.1)) :=
    e.continuousOn_symm.comp_continuous (cg.comp continuous_subtype_val) fun w => w.2.2.2
  let t : W → ℝ := fun w => |w.1.2|
  have ct' : Continuous t := by fun_prop
  have tlt : ∀ w : W, t w < 1 := fun w => abs_lt.2 ⟨w.2.1, w.2.2.1⟩
  let v : W → VFC.Rn (A.charts.dim true) := fun w =>
    (1 - t w)⁻¹ • pairCoord A true (e.symm (g w.1))
  have cv : Continuous v := ((continuous_const.sub ct').inv₀ fun w => (sub_pos.2 (tlt w)).ne').smul
    ((pairCoord A true).continuous.comp cz')
  have cu : Continuous (fun w : W => w.1.1.2) := by fun_prop
  have hmem : ∀ w : W, ((w.1.1.2, v w), (⟨t w, abs_nonneg _, (tlt w).le⟩ : unitInterval),
      e.symm (g w.1)) ∈ doubleDeformation (pairCoord A false) (pairCoord A true) := fun w => by
    refine ⟨?_, (smul_inv_smul₀ (sub_pos.2 (tlt w)).ne' _).symm⟩
    have hs : e.symm (g w.1) ∈ e.source := e.map_target w.2.2.2
    show pairCoord A false (e.symm (g w.1)) = t w • w.1.1.2
    rw [← hc _ hs, e.right_inv w.2.2.2]
  let r : C(W, U) := ⟨fun w => ⟨⟨_, hmem w⟩, tlt w, e.map_target w.2.2.2⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      ((cu.prod_mk cv).prod_mk ((ct'.subtype_mk _).prod_mk cz')) _) _⟩
  refine ⟨U, hU, ⟨by rw [hp]; exact one_pos, he⟩, good_of_retract _ U _ ?_ W hW i r ?_⟩
  · rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_self]
    unfold nbound pairShift
    omega
  · ext1 q
    have ez : e.symm (g (((e q.1.1.2.2).1, q.1.1.1.1), (q.1.1.2.1 : ℝ))) = q.1.1.2.2 := by
      rw [key]
      exact e.left_inv q.2.2
    have em : |(q.1.1.2.1 : ℝ)| = (q.1.1.2.1 : ℝ) := abs_of_nonneg q.1.1.2.1.2.1
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (Subtype.ext em) ez)
    show (1 - |(q.1.1.2.1 : ℝ)|)⁻¹ • pairCoord A true
      (e.symm (g (((e q.1.1.2.2).1, q.1.1.1.1), (q.1.1.2.1 : ℝ)))) = q.1.1.1.2
    rw [ez, em, q.1.2.2, inv_smul_smul₀ (sub_pos.2 q.2.1).ne']

theorem loc_Mid (h : Proto A) : Loc (nbound A) (Mid A) := by
  intro p
  rcases eq_or_lt_of_le p.1.2.1.2.1 with h0 | h0
  · exact mid_zero A h p h0.symm
  rcases eq_or_lt_of_le p.1.2.1.2.2 with h1 | h1
  · exact mid_one A h p h1
  exact mid_interior A h p h0 h1

end ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf
end
