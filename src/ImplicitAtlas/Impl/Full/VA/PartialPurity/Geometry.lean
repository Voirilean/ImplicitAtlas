import ImplicitAtlas.Impl.Full.VA.DeformationCharts.Basic
import ImplicitAtlas.Specs.Full.HA.RelativeDuality

/-!
# Geometry of the deformation space near the support

The slice `t_α = 1` (`α ∈ I`) of `X_{I,J,𝒜}` is a manifold with boundary of the expected
dimension minus `|I|` whose boundary is the atlas boundary; the atlas boundary meets the
orthant faces only at points where the face is not contained in it; and the support of a
point of `X` meets the slice in finitely many points.
-/

open TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Impl.Full.VA.DeformationCharts

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- The slice `t_α = 1` for `α ∈ I`. -/
def sliceOne : Set ↥(VA.deform A I J) := {p | ∀ a ∈ I, p.val.2.1 a = 1}

abbrev Slice := ↥(sliceOne A I J)

/-- The indicator time vector of `I`. -/
def timeOne : ι → ℝ := fun a => if a ∈ I then 1 else 0

theorem positiveIndex_timeOne : VA.positiveIndex (timeOne I) = I := by
  ext a
  rw [VA.mem_positiveIndex]
  by_cases h : a ∈ I
  · simp only [timeOne, if_pos h]
    exact ⟨fun _ => h, fun _ => one_pos⟩
  · simp only [timeOne, if_neg h]
    exact ⟨fun c => absurd c (lt_irrefl 0), fun c => absurd c h⟩

theorem slice_time (w : Slice A I J) : w.val.val.2.1 = timeOne I := by
  funext a
  by_cases h : a ∈ I
  · simp only [timeOne, if_pos h]
    exact w.property a h
  · simp only [timeOne, if_neg h]
    exact VA.deform_time_zero A I J w.val h

/-- The chart point of a point of the slice. -/
def slicePoint (w : Slice A I J) : A.charts.space J := w.val.val.2.2

theorem continuous_slicePoint : Continuous (slicePoint A I J) :=
  continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

theorem slice_extraZero (w : Slice A I J) : slicePoint A I J w ∈ GA.extraZero A.charts I J := by
  intro a ha
  have h := VA.deform_coord A I J w.val a
  rw [VA.deform_time_zero A I J w.val ha, zero_smul] at h
  exact h

theorem slice_foot (w : Slice A I J) :
    ∃ y ∈ A.charts.reg I, GA.Foot A.transitions I J (slicePoint A I J w) y := by
  have h := VA.deform_posFoot A I J w.val
  rw [slice_time, positiveIndex_timeOne] at h
  exact h

theorem slice_coord (w : Slice A I J) (a : ↥J) (ha : a.val ∈ I) :
    A.charts.coord J a (slicePoint A I J w) = w.val.val.1 ⟨a.val, Finset.mem_univ _⟩ := by
  have h := VA.deform_coord A I J w.val a
  rw [w.property _ ha, one_smul] at h
  exact h

/-! ## The chart of the slice given by a local projection -/

section Chart

variable (hIJ : I ⊆ J) {H : Type} [TopologicalSpace H]
  (e : PartialHomeomorph (A.charts.space J) (H × GA.E A.lab (J \ I)))
  (hreg : ∀ z ∈ e.source, z ∈ A.charts.reg J)
  (hfoot : ∀ z ∈ e.source, ∀ (hz : z ∈ GA.extraZero A.charts I J),
    (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I)
  (he : ∀ z ∈ e.source, (e z).2 = GA.added A.charts I J z)

/-- The obstruction vector of the point of the slice over `x` with free part `v`. -/
def sliceVec (x : A.charts.space J) (v : GA.E A.lab (Finset.univ \ I)) :
    GA.E A.lab Finset.univ := fun a =>
  if h : a.val ∈ I then A.charts.coord J ⟨a.val, hIJ h⟩ x
  else v ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, h⟩⟩

include he in
theorem chart_extraZero (q : H × GA.E A.lab (Finset.univ \ I)) (hq : (q.1, 0) ∈ e.target) :
    e.symm (q.1, 0) ∈ GA.extraZero A.charts I J := by
  intro a ha
  have h := he _ (e.map_target hq)
  rw [e.right_inv hq] at h
  exact (congrFun h ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, ha⟩⟩).symm

include hreg hfoot he in
theorem chart_mem (q : H × GA.E A.lab (Finset.univ \ I)) (hq : (q.1, 0) ∈ e.target) :
    (sliceVec A I J hIJ (e.symm (q.1, 0)) q.2, timeOne I, e.symm (q.1, 0)) ∈
      VA.deform A I J := by
  have hx := e.map_target hq
  have hz := chart_extraZero A I J e he q hq
  refine (VA.mem_deform A I J).2 ⟨hIJ, hreg _ hx, fun a => ?_, fun a ha => ?_, fun a => ?_, ?_⟩
  · by_cases h : a ∈ I
    · simp only [timeOne, if_pos h]
      exact zero_le_one
    · simp only [timeOne, if_neg h]
      exact le_refl _
  · exact if_neg ha
  · by_cases ha : a.val ∈ I
    · show _ = timeOne I a.val • sliceVec A I J hIJ _ _ ⟨a.val, Finset.mem_univ _⟩
      rw [show timeOne I a.val = 1 from if_pos ha, one_smul]
      unfold sliceVec
      rw [dif_pos ha]
    · show _ = timeOne I a.val • sliceVec A I J hIJ _ _ ⟨a.val, Finset.mem_univ _⟩
      rw [show timeOne I a.val = 0 from if_neg ha, zero_smul]
      exact hz a ha
  · rw [show VA.positiveIndex (sliceVec A I J hIJ (e.symm (q.1, 0)) q.2, timeOne I,
      e.symm (q.1, 0)).2.1 = I from positiveIndex_timeOne I]
    exact ⟨_, hfoot _ hx hz, ⟨hIJ, hz, rfl⟩⟩

/-- The point of the slice with chart coordinates `q`. -/
def chartInv (q : H × GA.E A.lab (Finset.univ \ I)) (hq : (q.1, 0) ∈ e.target) : Slice A I J :=
  ⟨⟨_, chart_mem A I J hIJ e hreg hfoot he q hq⟩, fun _ ha => if_pos ha⟩

theorem continuous_chartInv :
    Continuous fun q : {q : H × GA.E A.lab (Finset.univ \ I) // (q.1, 0) ∈ e.target} =>
      chartInv A I J hIJ e hreg hfoot he q.1 q.2 := by
  have hx : Continuous fun q : {q : H × GA.E A.lab (Finset.univ \ I) // (q.1, 0) ∈ e.target} =>
      e.symm (q.1.1, 0) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prod_mk continuous_const) (fun q => q.2)
  refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prod_mk ?_
    (Continuous.prod_mk continuous_const hx)) _) _
  refine continuous_pi fun a => ?_
  unfold sliceVec
  by_cases h : a.val ∈ I
  · simp only [dif_pos h]
    exact (A.charts.continuous_coord J ⟨a.val, hIJ h⟩).comp hx
  · simp only [dif_neg h]
    exact (continuous_apply _).comp (continuous_snd.comp continuous_subtype_val)

/-- The free part of the obstruction vector. -/
def freeVec (w : Slice A I J) : GA.E A.lab (Finset.univ \ I) :=
  fun a => w.val.val.1 ⟨a.val, Finset.mem_univ _⟩

theorem continuous_freeVec : Continuous (freeVec A I J) :=
  continuous_pi fun _ => (continuous_apply _).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))

include he in
theorem chart_apply_zero (w : Slice A I J) (hw : slicePoint A I J w ∈ e.source) :
    e (slicePoint A I J w) = ((e (slicePoint A I J w)).1, 0) := by
  refine Prod.ext rfl ?_
  rw [he _ hw]
  funext a
  have hz := slice_extraZero A I J w
  exact hz ⟨a.val, (Finset.mem_sdiff.1 a.2).1⟩ (Finset.mem_sdiff.1 a.2).2

open Classical in
/-- The chart `w ↦ (e(x), e_{𝒜∖I})` of the slice. -/
def sliceChart (w₀ : Slice A I J) :
    PartialHomeomorph (Slice A I J) (H × GA.E A.lab (Finset.univ \ I)) where
  toFun w := ((e (slicePoint A I J w)).1, freeVec A I J w)
  invFun q := if h : (q.1, 0) ∈ e.target then chartInv A I J hIJ e hreg hfoot he q h else w₀
  source := slicePoint A I J ⁻¹' e.source
  target := {q | (q.1, 0) ∈ e.target}
  map_source' w hw := by
    show (_, (0 : GA.E A.lab (J \ I))) ∈ e.target
    rw [← chart_apply_zero A I J e he w hw]
    exact e.map_source hw
  map_target' q hq := by
    show slicePoint A I J (dite _ _ _) ∈ e.source
    rw [dif_pos (show (q.1, (0 : GA.E A.lab (J \ I))) ∈ e.target from hq)]
    exact e.map_target hq
  left_inv' w hw := by
    have h0 : ((e (slicePoint A I J w)).1, (0 : GA.E A.lab (J \ I))) ∈ e.target := by
      rw [← chart_apply_zero A I J e he w hw]
      exact e.map_source hw
    show dite _ _ _ = w
    rw [dif_pos h0]
    have hx : e.symm ((e (slicePoint A I J w)).1, 0) = slicePoint A I J w := by
      rw [← chart_apply_zero A I J e he w hw]
      exact e.left_inv hw
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext (slice_time A I J w).symm hx)))
    show sliceVec A I J hIJ (e.symm ((e (slicePoint A I J w)).1, 0)) (freeVec A I J w) =
      w.val.val.1
    rw [hx]
    funext a
    unfold sliceVec freeVec
    by_cases h : a.val ∈ I
    · rw [dif_pos h]
      exact slice_coord A I J w ⟨a.val, hIJ h⟩ h
    · rw [dif_neg h]
  right_inv' q hq := by
    show ((e (slicePoint A I J (dite _ _ _))).1, freeVec A I J (dite _ _ _)) = q
    rw [dif_pos (show (q.1, (0 : GA.E A.lab (J \ I))) ∈ e.target from hq)]
    refine Prod.ext ?_ ?_
    · show (e (e.symm (q.1, 0))).1 = q.1
      rw [e.right_inv hq]
    · funext a
      show sliceVec A I J hIJ (e.symm (q.1, 0)) q.2 ⟨a.val, Finset.mem_univ _⟩ = q.2 a
      unfold sliceVec
      rw [dif_neg (Finset.mem_sdiff.1 a.2).2]
  open_source := e.open_source.preimage (continuous_slicePoint A I J)
  open_target := e.open_target.preimage (continuous_fst.prod_mk continuous_const)
  continuousOn_toFun := by
    refine ContinuousOn.prod ?_ (continuous_freeVec A I J).continuousOn
    exact continuous_fst.comp_continuousOn
      (e.continuousOn.comp (continuous_slicePoint A I J).continuousOn (fun w hw => hw))
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    refine (continuous_chartInv A I J hIJ e hreg hfoot he).congr (fun q => ?_)
    show _ = dite _ _ _
    rw [dif_pos q.2]

end Chart

/-! ## Local models of the slice -/

theorem finrank_E (S : Finset ι) : Module.finrank ℝ (GA.E A.lab S) = GA.dimE A.lab S := by
  rw [Module.finrank_pi_fintype ℝ]
  exact Finset.sum_coe_sort S (fun a => A.lab.dim a)

theorem dimE_split : GA.dimE A.lab (Finset.univ \ I) + GA.dimE A.lab I =
    GA.dimE A.lab Finset.univ :=
  Finset.sum_sdiff (Finset.subset_univ I)

/-- A local projection around a point of the slice, shrunk into the regular loci. -/
theorem exists_shrunk (hIJ : I ⊆ J) (w : Slice A I J) :
    slicePoint A I J w ∈ A.charts.reg J ∧ GA.LocalProjection A.charts d I J (slicePoint A I J w) ∧
      ∃ U : Set (A.charts.space J), IsOpen U ∧ slicePoint A I J w ∈ U ∧ U ⊆ A.charts.reg J ∧
        ∀ z ∈ U, ∀ (hz : z ∈ GA.extraZero A.charts I J),
          (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I := by
  obtain ⟨y, hy, hf⟩ := slice_foot A I J w
  obtain ⟨hx, hp, _⟩ := A.lifts I J hIJ _ y hf hy
  obtain ⟨U, hUo, hxU, hUreg, hU⟩ := exists_regular_nbhd A J I _ y hy hf hx
  exact ⟨hx, hp, U, hUo, hxU, hUreg, fun z hz hz' => hU z hz I (Finset.Subset.refl _) hIJ hz'⟩

theorem exists_sliceChart (hIJ : I ⊆ J) (m : ℕ) [NeZero m]
    (hm : (m : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (w : Slice A I J) :
    ∃ c : PartialHomeomorph (Slice A I J) (EuclideanHalfSpace m), w ∈ c.source ∧
      (∀ z ∈ c.source, ((c z).1 0 = 0 ↔ slicePoint A I J z ∈ A.charts.bd J)) ∧
      ∃ S ∈ HA.tameModels m, ∀ z ∈ c.source, (slicePoint A I J z ∈ A.charts.bd J ↔ c z ∈ S) := by
  have hsplit := dimE_split A I
  obtain ⟨_, hp, U, hUo, hxU, hUreg, hU⟩ := exists_shrunk A I J hIJ w
  rcases hp with ⟨k, hk, e, hxe, he⟩ | ⟨k, hk, e, hxe, _, he⟩
  · set e' := e.restr U with he'
    have hsrc : e'.source = e.source ∩ U := by rw [he', e.restr_source' U hUo]
    have h1 : ∀ z ∈ e'.source, z ∈ A.charts.reg J := fun z hz => hUreg (hsrc ▸ hz).2
    have h2 : ∀ z ∈ e'.source, ∀ (hz : z ∈ GA.extraZero A.charts I J),
        (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I :=
      fun z hz => hU z (hsrc ▸ hz).2
    have h3 : ∀ z ∈ e'.source, (e' z).2 = GA.added A.charts I J z :=
      fun z hz => (he z (hsrc ▸ hz).1).1
    let φ := sliceChart A I J hIJ e' h1 h2 h3 w
    have hZ : Module.finrank ℝ (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) = m := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_E]
      omega
    obtain ⟨Θ, hΘs, hΘ⟩ := interiorCorner 0 m m (Nat.zero_add m)
      (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) hZ
    let g : (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) ≃ₜ
        ((Fin 0 → R0) × (VFC.Rn k × GA.E A.lab (Finset.univ \ I))) :=
      { toFun := fun q => (fun i => i.elim0, q)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun q => Prod.ext (funext fun i => i.elim0) rfl
        continuous_toFun := (continuous_pi fun i => i.elim0).prod_mk continuous_id
        continuous_invFun := continuous_snd }
    let c := (φ.transHomeomorph g).trans Θ
    have hc : c.source = φ.source := by
      show φ.source ∩ _ = φ.source
      rw [hΘs, preimage_univ, inter_univ]
    have hnb : ∀ z ∈ c.source, slicePoint A I J z ∉ A.charts.bd J := by
      intro z hz
      rw [hc] at hz
      have hz' : slicePoint A I J z ∈ e'.source := hz
      exact (he _ (hsrc ▸ hz').1).2
    have h0 : ∀ z, (c z).1 0 ≠ 0 := by
      intro z h
      obtain ⟨i, _⟩ := (hΘ (g (φ z))).1 h
      exact i.elim0
    refine ⟨c, ?_, fun z hz => ?_, ∅, Or.inl rfl, fun z hz => ?_⟩
    · rw [hc]
      show slicePoint A I J w ∈ e'.source
      rw [hsrc]
      exact ⟨hxe, hxU⟩
    · exact ⟨fun h => absurd h (h0 z), fun h => absurd h (hnb z hz)⟩
    · exact ⟨fun h => absurd h (hnb z hz), fun h => h.elim⟩
  · set e' := e.restr U with he'
    have hsrc : e'.source = e.source ∩ U := by rw [he', e.restr_source' U hUo]
    have h1 : ∀ z ∈ e'.source, z ∈ A.charts.reg J := fun z hz => hUreg (hsrc ▸ hz).2
    have h2 : ∀ z ∈ e'.source, ∀ (hz : z ∈ GA.extraZero A.charts I J),
        (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I :=
      fun z hz => hU z (hsrc ▸ hz).2
    have h3 : ∀ z ∈ e'.source, (e' z).2 = GA.added A.charts I J z :=
      fun z hz => (he z (hsrc ▸ hz).1).1
    let φ := sliceChart A I J hIJ e' h1 h2 h3 w
    have hZ : Module.finrank ℝ (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) =
        k + GA.dimE A.lab (Finset.univ \ I) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_E]
    obtain ⟨Θ, hΘs, hΘ, S, hS, hΘS⟩ := boundaryCorner 0 (k + GA.dimE A.lab (Finset.univ \ I)) m
      (by omega) (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) hZ
    let g : ((R0 × VFC.Rn k) × GA.E A.lab (Finset.univ \ I)) ≃ₜ
        ((R0 × (Fin 0 → R0)) × (VFC.Rn k × GA.E A.lab (Finset.univ \ I))) :=
      { toFun := fun q => ((q.1.1, fun i => i.elim0), (q.1.2, q.2))
        invFun := fun r => ((r.1.1, r.2.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun r => Prod.ext (Prod.ext rfl (funext fun i => i.elim0)) rfl
        continuous_toFun := ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_pi fun i => i.elim0)).prod_mk
            ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
        continuous_invFun := ((continuous_fst.comp continuous_fst).prod_mk
          (continuous_fst.comp continuous_snd)).prod_mk (continuous_snd.comp continuous_snd) }
    let c := (φ.transHomeomorph g).trans Θ
    have hc : c.source = φ.source := by
      show φ.source ∩ _ = φ.source
      rw [hΘs, preimage_univ, inter_univ]
    have hbd : ∀ z ∈ c.source, (slicePoint A I J z ∈ A.charts.bd J ↔
        (g (φ z)).1.1.1 = 0) := by
      intro z hz
      rw [hc] at hz
      have hz' : slicePoint A I J z ∈ e'.source := hz
      exact (he _ (hsrc ▸ hz').1).2
    refine ⟨c, ?_, fun z hz => ?_, S, hS, fun z hz => ?_⟩
    · rw [hc]
      show slicePoint A I J w ∈ e'.source
      rw [hsrc]
      exact ⟨hxe, hxU⟩
    · rw [hbd z hz]
      refine (hΘ (g (φ z))).trans ⟨?_, Or.inl⟩
      rintro (h | ⟨i, _⟩)
      · exact h
      · exact i.elim0
    · exact (hbd z hz).trans (hΘS (g (φ z)))

/-- The part of the slice over the atlas boundary. -/
def sliceBd : Set (Slice A I J) := slicePoint A I J ⁻¹' A.charts.bd J

theorem exists_slice_manifold (hIJ : I ⊆ J) (m : ℕ) [NeZero m]
    (hm : (m : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) :
    ∃ c : ChartedSpace (EuclideanHalfSpace m) (Slice A I J),
      letI := c
      HA.IsTameBoundarySubmanifold m (Slice A I J) (sliceBd A I J) ∧
        HA.IsTameBoundarySubmanifold m (Slice A I J) ∅ := by
  choose φ hmem hb S hS hN using exists_sliceChart A I J hIJ m hm
  letI c : ChartedSpace (EuclideanHalfSpace m) (Slice A I J) :=
    { atlas := Set.range φ
      chartAt := φ
      mem_chart_source := hmem
      chart_mem_atlas := fun x => mem_range_self x }
  refine ⟨c, ⟨?_, (A.charts.bd_closed J).preimage (continuous_slicePoint A I J), ?_⟩,
    empty_subset _, isClosed_empty, ?_⟩
  · intro x hx ⟨f, hf, hxf, hpos⟩
    obtain ⟨w, rfl⟩ := hf
    rw [(hb w x hxf).2 hx] at hpos
    exact lt_irrefl _ hpos
  · intro x
    exact ⟨φ x, mem_range_self x, hmem x, (φ x).source, (φ x).open_source, hmem x,
      subset_refl _, S x, hS x, fun z hz => hN x z hz⟩
  · intro x
    exact ⟨φ x, mem_range_self x, hmem x, (φ x).source, (φ x).open_source, hmem x,
      subset_refl _, ∅, Or.inl rfl, fun z _ => ⟨fun h => h.elim, fun h => h.elim⟩⟩

/-- In dimension zero the slice is discrete and avoids the atlas boundary. -/
theorem slice_discrete (hIJ : I ⊆ J) (hm : d + (GA.dimE A.lab Finset.univ : ℤ) = 0) :
    DiscreteTopology (Slice A I J) ∧ sliceBd A I J = ∅ := by
  have hsplit := dimE_split A I
  have key : ∀ w : Slice A I J, IsOpen ({w} : Set (Slice A I J)) ∧
      slicePoint A I J w ∉ A.charts.bd J := by
    intro w
    obtain ⟨_, hp, U, hUo, hxU, hUreg, hU⟩ := exists_shrunk A I J hIJ w
    rcases hp with ⟨k, hk, e, hxe, he⟩ | ⟨k, hk, _⟩
    swap
    · omega
    refine ⟨?_, (he _ hxe).2⟩
    set e' := e.restr U with he'
    have hsrc : e'.source = e.source ∩ U := by rw [he', e.restr_source' U hUo]
    have h1 : ∀ z ∈ e'.source, z ∈ A.charts.reg J := fun z hz => hUreg (hsrc ▸ hz).2
    have h2 : ∀ z ∈ e'.source, ∀ (hz : z ∈ GA.extraZero A.charts I J),
        (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I :=
      fun z hz => hU z (hsrc ▸ hz).2
    have h3 : ∀ z ∈ e'.source, (e' z).2 = GA.added A.charts I J z :=
      fun z hz => (he z (hsrc ▸ hz).1).1
    let φ := sliceChart A I J hIJ e' h1 h2 h3 w
    have hZ : Module.finrank ℝ (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) = 0 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_E]
      omega
    have : Subsingleton (VFC.Rn k × GA.E A.lab (Finset.univ \ I)) :=
      Module.finrank_zero_iff.1 hZ
    have hw : w ∈ φ.source := by
      show slicePoint A I J w ∈ e'.source
      rw [hsrc]
      exact ⟨hxe, hxU⟩
    have e1 : φ.source = {w} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hw, fun z hz => ?_⟩
      exact φ.injOn hz hw (Subsingleton.elim _ _)
    rw [← e1]
    exact φ.open_source
  refine ⟨?_, ?_⟩
  · exact singletons_open_iff_discrete.1 (fun w => (key w).1)
  · exact eq_empty_of_forall_not_mem (fun w hw => (key w).2 hw)

/-! ## The support of a point -/

/-- The fibre of `ψ_{∅J}` over a point of the base. -/
theorem finite_fibre (x0 : X) :
    {x : A.charts.space J | GA.Foot A.transitions ∅ J x (A.base x0)}.Finite := by
  rcases Set.eq_empty_or_nonempty
    {x : A.charts.space J | GA.Foot A.transitions ∅ J x (A.base x0)} with h | ⟨x1, h1⟩
  · rw [h]
    exact finite_empty
  refine (Set.finite_range (fun g : GA.Gamma A.lab J => A.charts.act J g x1)).subset ?_
  intro x hx
  obtain ⟨_, z1, e1⟩ := h1
  obtain ⟨h, z, e2⟩ := hx
  have : A.transitions.psi ∅ J h ⟨x1, z1⟩ = A.transitions.psi ∅ J h ⟨x, z⟩ :=
    Subtype.ext (e1.trans e2.symm)
  obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ J h _ _).1 this
  exact ⟨g, hg⟩

theorem isClosed_supp_point (x0 : X) :
    IsClosed (VA.supp A I J ⟨{x0}, isCompact_singleton⟩) := by
  have e : VA.supp A I J ⟨{x0}, isCompact_singleton⟩ =
      (fun p : ↥(VA.deform A I J) => p.val.1) ⁻¹' {0} ∩
      (fun p : ↥(VA.deform A I J) => p.val.2.2) ⁻¹'
        {x : A.charts.space J | GA.Foot A.transitions ∅ J x (A.base x0)} := by
    ext p
    refine ⟨fun ⟨h0, x, hx, hf⟩ => ⟨h0, ?_⟩, fun ⟨h0, hf⟩ => ⟨h0, x0, rfl, hf⟩⟩
    obtain rfl : x = x0 := hx
    exact hf
  rw [e]
  exact (isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)).inter
    ((finite_fibre A J x0).isClosed.preimage
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem finite_slice_supp (x0 : X) :
    (Subtype.val ⁻¹' VA.supp A I J ⟨{x0}, isCompact_singleton⟩ : Set (Slice A I J)).Finite := by
  refine Set.Finite.of_finite_image (f := slicePoint A I J) ?_ ?_
  · refine (finite_fibre A J x0).subset ?_
    rintro _ ⟨w, ⟨_, x, hx, hf⟩, rfl⟩
    obtain rfl : x = x0 := hx
    exact hf
  · intro a ha b hb hab
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ hab)))
    · exact ha.1.trans hb.1.symm
    · rw [slice_time, slice_time]

/-! ## Moving off the atlas boundary along a face -/

theorem exists_off_bd (p : ↥(VA.deform A I J)) (hbd : p ∈ VA.boundaryPart A I J) (a : ι)
    (ha : p.val.2.1 a = 0) (V : Set ↥(VA.deform A I J)) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ z ∈ V, z.val.2.1 a = 0 ∧ z ∉ VA.boundaryPart A I J := by
  have hIJ := VA.deform_subset A I J p
  set P := VA.positiveIndex p.val.2.1 with hP
  have hPI : P ⊆ I := VA.deform_positive_subset A I J p
  have hPJ : P ⊆ J := hPI.trans hIJ
  obtain ⟨y, hy, hf⟩ := VA.deform_posFoot A I J p
  obtain ⟨hx, hpr, _⟩ := A.lifts P J hPJ _ y hf hy
  obtain ⟨U, hUo, hxU, hUreg, hU⟩ := exists_regular_nbhd A J P _ y hy hf hx
  have hxbd : p.val.2.2 ∈ A.charts.bd J := hbd
  rcases hpr with ⟨k, _, e, hxe, he⟩ | ⟨k, _, e, hxe, _, he⟩
  · exact absurd hxbd (he _ hxe).2
  set e' := e.restr U with he'
  have hsrc : e'.source = e.source ∩ U := by rw [he', e.restr_source' U hUo]
  have hxe' : p.val.2.2 ∈ e'.source := hsrc ▸ ⟨hxe, hxU⟩
  have he2 : ∀ z ∈ e'.source, (e' z).2 = GA.added A.charts P J z ∧
      (z ∈ A.charts.bd J ↔ (e' z).1.1.val = 0) := fun z hz => he z (hsrc ▸ hz).1
  set c := e' p.val.2.2 with hcdef
  have hc0 : c.1.1.val = 0 := (he2 _ hxe').2.1 hxbd
  let q : R0 → (R0 × VFC.Rn k) × GA.E A.lab (J \ P) := fun s =>
    ((⟨c.1.1.val + s.val, show (0 : ℝ) ≤ c.1.1.val + s.val from add_nonneg c.1.1.2 s.2⟩,
      c.1.2), c.2)
  have hq : Continuous q :=
    (((continuous_const.add continuous_subtype_val).subtype_mk _).prod_mk
      continuous_const).prod_mk continuous_const
  let O : Set R0 := q ⁻¹' e'.target
  have hO : IsOpen O := e'.open_target.preimage hq
  have hq0 : q ⟨0, le_refl (0 : ℝ)⟩ = c := by
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    show c.1.1.val + 0 = c.1.1.val
    exact add_zero _
  have h0O : (⟨0, le_refl (0 : ℝ)⟩ : R0) ∈ O := by
    show q _ ∈ e'.target
    rw [hq0]
    exact e'.map_source hxe'
  let γ : O → A.charts.space J := fun s => e'.symm (q s.val)
  have hγ : Continuous γ :=
    e'.continuousOn_symm.comp_continuous (hq.comp continuous_subtype_val) (fun s => s.2)
  have hγs : ∀ s : O, γ s ∈ e'.source := fun s => e'.map_target s.2
  have hγadd : ∀ s : O, GA.added A.charts P J (γ s) = GA.added A.charts P J p.val.2.2 := by
    intro s
    rw [← (he2 _ (hγs s)).1, ← (he2 _ hxe').1]
    show (e' (e'.symm (q s.val))).2 = c.2
    rw [e'.right_inv s.2]
  let vec : O → GA.E A.lab Finset.univ := fun s b =>
    if h : b.val ∈ P then (p.val.2.1 b.val)⁻¹ • A.charts.coord J ⟨b.val, hPJ h⟩ (γ s)
    else p.val.1 b
  have hzero : ∀ (s : O) (b : ↥J), b.val ∉ P → A.charts.coord J b (γ s) = 0 := by
    intro s b hb
    have h := congrFun (hγadd s) ⟨b.val, Finset.mem_sdiff.2 ⟨b.2, hb⟩⟩
    refine h.trans ?_
    show A.charts.coord J b p.val.2.2 = 0
    rw [VA.deform_coord A I J p b]
    have : p.val.2.1 b.val = 0 :=
      le_antisymm (not_lt.1 (fun c => hb (VA.mem_positiveIndex.2 c)))
        (VA.deform_nonneg A I J p _)
    rw [this, zero_smul]
  have hmem : ∀ s : O, (vec s, p.val.2.1, γ s) ∈ VA.deform A I J := by
    intro s
    have hs : γ s ∈ U := (hsrc ▸ hγs s).2
    have hez : γ s ∈ GA.extraZero A.charts P J := fun b hb => hzero s b hb
    refine (VA.mem_deform A I J).2 ⟨hIJ, hUreg hs, VA.deform_nonneg A I J p,
      fun b hb => VA.deform_time_zero A I J p hb, fun b => ?_, ?_⟩
    · show _ = p.val.2.1 b.val • vec s ⟨b.val, Finset.mem_univ _⟩
      by_cases h : b.val ∈ P
      · have hne : p.val.2.1 b.val ≠ 0 := (VA.mem_positiveIndex.1 h).ne'
        simp only [vec, dif_pos h]
        rw [smul_inv_smul₀ hne]
      · have : p.val.2.1 b.val = 0 :=
          le_antisymm (not_lt.1 (fun c => h (VA.mem_positiveIndex.2 c)))
            (VA.deform_nonneg A I J p _)
        rw [this, zero_smul]
        exact hzero s b h
    · show ∃ y ∈ A.charts.reg P, GA.Foot A.transitions P J (γ s) y
      exact ⟨_, hU _ hs P (Finset.Subset.refl _) hPJ hez, ⟨hPJ, hez, rfl⟩⟩
  let pt : O → ↥(VA.deform A I J) := fun s => ⟨_, hmem s⟩
  have hpt : Continuous pt := by
    refine Continuous.subtype_mk (Continuous.prod_mk ?_ (Continuous.prod_mk continuous_const hγ)) _
    refine continuous_pi fun b => ?_
    by_cases h : b.val ∈ P
    · simp only [vec, dif_pos h]
      exact ((A.charts.continuous_coord J ⟨b.val, hPJ h⟩).comp hγ).const_smul _
    · simp only [vec, dif_neg h]
      exact continuous_const
  have hpt0 : pt ⟨_, h0O⟩ = p := by
    have hg0 : γ ⟨_, h0O⟩ = p.val.2.2 := by
      show e'.symm (q _) = p.val.2.2
      rw [hq0]
      exact e'.left_inv hxe'
    refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl hg0))
    funext b
    show vec _ b = p.val.1 b
    by_cases h : b.val ∈ P
    · simp only [vec, dif_pos h]
      rw [hg0, VA.deform_coord A I J p ⟨b.val, hPJ h⟩,
        inv_smul_smul₀ (VA.mem_positiveIndex.1 h).ne']
    · simp only [vec, dif_neg h]
  have hopen : IsOpen (Subtype.val '' (pt ⁻¹' V) : Set R0) :=
    hO.isOpenMap_subtype_val _ (hV.preimage hpt)
  have h0 : (⟨0, le_refl (0 : ℝ)⟩ : R0) ∈ Subtype.val '' (pt ⁻¹' V) :=
    ⟨⟨_, h0O⟩, show pt _ ∈ V by rw [hpt0]; exact hpV, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ h0
  have hs : (⟨ε / 2, (half_pos hε).le⟩ : R0) ∈ Metric.ball (⟨0, le_refl (0 : ℝ)⟩ : R0) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |ε / 2 - 0| < ε
    rw [sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨s, hsV, hsε⟩ := hball hs
  refine ⟨pt s, hsV, ha, fun hb => ?_⟩
  have h := (he2 _ (hγs s)).2.1 hb
  change (e' (e'.symm (q s.val))).1.1.val = 0 at h
  rw [e'.right_inv s.2] at h
  change c.1.1.val + s.val.val = 0 at h
  rw [hc0, zero_add, hsε] at h
  exact (half_pos hε).ne' h

end ImplicitAtlas.Full.VA.PartialPurity
