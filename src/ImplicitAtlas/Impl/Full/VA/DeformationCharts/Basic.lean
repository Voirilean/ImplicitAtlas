import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Impl.Full.VA.DeformationCharts.Corner

/-!
Pardon, arXiv:1309.2370v6, Lemma 4.3.1 (manifold part): charts for the deformation to the
normal cone `X_{I,J,A}`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.VA.DeformationCharts

open ImplicitAtlas.Full Set

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- A neighbourhood of a point of `X_J^reg` on which all footprint maps to the intermediate
levels `M ⊇ K` take regular values. -/
theorem exists_regular_nbhd (K : Finset ι) (x0 : A.charts.space J)
    (y : A.charts.space K) (hy : y ∈ A.charts.reg K)
    (hfoot : GA.Foot A.transitions K J x0 y) (hx0 : x0 ∈ A.charts.reg J) :
    ∃ U : Set (A.charts.space J), IsOpen U ∧ x0 ∈ U ∧ U ⊆ A.charts.reg J ∧
      ∀ z ∈ U, ∀ M, K ⊆ M → ∀ (hMJ : M ⊆ J) (hz : z ∈ GA.extraZero A.charts M J),
        (A.transitions.psi M J hMJ ⟨z, hz⟩).val ∈ A.charts.reg M := by
  have key : ∀ M : Finset ι, ∃ U : Set (A.charts.space J), IsOpen U ∧
      (K ⊆ M → M ⊆ J → x0 ∈ U ∧ ∀ z ∈ U, ∀ (hMJ : M ⊆ J) (hz : z ∈ GA.extraZero A.charts M J),
        (A.transitions.psi M J hMJ ⟨z, hz⟩).val ∈ A.charts.reg M) := by
    intro M
    by_cases hM : K ⊆ M ∧ M ⊆ J
    swap
    · exact ⟨∅, isOpen_empty, fun h1 h2 => absurd ⟨h1, h2⟩ hM⟩
    obtain ⟨hKM, hMJ⟩ := hM
    have ho : IsOpen {z : GA.extraZero A.charts M J |
        (A.transitions.psi M J hMJ z).val ∈ A.charts.reg M} :=
      (A.reg_open M).preimage
        (continuous_subtype_val.comp (A.transitions.cont M J hMJ))
    obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ho
    obtain ⟨w, hw, hwy⟩ := (A.compatible.2.1 K M J hKM hMJ x0 y).1 hfoot
    have hwreg := (A.lifts K M hKM w y hwy hy).1
    obtain ⟨h', hz0, hpsi⟩ := hw
    have hx0U : x0 ∈ U := by
      have : (⟨x0, hz0⟩ : GA.extraZero A.charts M J) ∈ Subtype.val ⁻¹' U := by
        rw [hUe]
        show (A.transitions.psi M J h' ⟨x0, hz0⟩).val ∈ A.charts.reg M
        rw [hpsi]
        exact hwreg
      exact this
    refine ⟨U, hU, fun _ _ => ⟨hx0U, fun z hzU _ hz => ?_⟩⟩
    have : (⟨z, hz⟩ : GA.extraZero A.charts M J) ∈ Subtype.val ⁻¹' U := hzU
    rw [hUe] at this
    exact this
  choose U hU hUp using key
  refine ⟨A.charts.reg J ∩ ⋂ M : Finset ι, ⋂ (_ : K ⊆ M ∧ M ⊆ J), U M,
    (A.reg_open J).inter (isOpen_iInter_of_finite fun M =>
      isOpen_iInter_of_finite fun _ => hU M),
    ⟨hx0, mem_iInter.2 fun M => mem_iInter.2 fun h => (hUp M h.1 h.2).1⟩,
    inter_subset_left, fun z hz M hKM hMJ hze => ?_⟩
  exact (hUp M hKM hMJ).2 z (mem_iInter.1 (mem_iInter.1 hz.2 M) ⟨hKM, hMJ⟩) hMJ hze

/-- Local parameters of `X_{I,J,A}` near a point, from a product chart of `X_J` over `X_K`. -/
theorem exists_param (hIJ : I ⊆ J) (p : ↥(VA.deform A I J)) (K : Finset ι) (hKI : K ⊆ I)
    (hKpos : ∀ a ∈ K, 0 < p.val.2.1 a)
    (U : Set (A.charts.space J)) (hUo : IsOpen U) (hxU : p.val.2.2 ∈ U)
    (hUreg : U ⊆ A.charts.reg J)
    (hUfoot : ∀ z ∈ U, ∀ M, K ⊆ M → ∀ (hMJ : M ⊆ J) (hz : z ∈ GA.extraZero A.charts M J),
      (A.transitions.psi M J hMJ ⟨z, hz⟩).val ∈ A.charts.reg M)
    {Y : Type} [TopologicalSpace Y]
    (e : PartialHomeomorph (A.charts.space J) (Y × GA.E A.lab (J \ K)))
    (hxe : p.val.2.2 ∈ e.source) (he : ∀ z ∈ e.source, (e z).2 = GA.added A.charts K J z) :
    ∃ ψ : PartialHomeomorph ↥(VA.deform A I J)
        (Y × GA.E A.lab (Finset.univ \ K) × (↥K → ℝ) × (↥(I \ K) → R0)),
      p ∈ ψ.source ∧ ∀ z ∈ ψ.source, z.val.2.2 ∈ e.source ∧ (ψ z).1 = (e z.val.2.2).1 ∧
        (∀ a : ↥(I \ K), ((ψ z).2.2.2 a).val = z.val.2.1 a.val) ∧ ∀ a ∈ K, 0 < z.val.2.1 a := by
  classical
  have hKJ : K ⊆ J := hKI.trans hIJ
  let P := Y × GA.E A.lab (Finset.univ \ K) × (↥K → ℝ) × (↥(I \ K) → R0)
  let t : P → ι → ℝ := fun w a =>
    if h : a ∈ K then w.2.2.1 ⟨a, h⟩
    else if h' : a ∈ I \ K then (w.2.2.2 ⟨a, h'⟩).val else 0
  have tK : ∀ (w : P) (a : ι) (h : a ∈ K), t w a = w.2.2.1 ⟨a, h⟩ := fun w a h => dif_pos h
  have tF : ∀ (w : P) (a : ι) (h : a ∈ I \ K), t w a = (w.2.2.2 ⟨a, h⟩).val := fun w a h => by
    have hk : a ∉ K := (Finset.mem_sdiff.1 h).2
    simp only [t, dif_neg hk, dif_pos h]
  have t0 : ∀ (w : P) (a : ι), a ∉ I → t w a = 0 := fun w a h => by
    have hk : a ∉ K := fun hk => h (hKI hk)
    have hf : a ∉ I \ K := fun hf => h (Finset.mem_sdiff.1 hf).1
    simp only [t, dif_neg hk, dif_neg hf]
  let c : P → GA.E A.lab (J \ K) := fun w a =>
    t w a.val • w.2.1 ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      (Finset.mem_sdiff.1 a.2).2⟩⟩
  let xw : P → A.charts.space J := fun w => e.symm (w.1, c w)
  let ew : P → GA.E A.lab Finset.univ := fun w a =>
    if h : a.val ∈ K then (t w a.val)⁻¹ • A.charts.coord J ⟨a.val, hKJ h⟩ (xw w)
    else w.2.1 ⟨a.val, Finset.mem_sdiff.2 ⟨a.2, h⟩⟩
  let W : Set P := {w | (∀ a : ↥K, 0 < w.2.2.1 a) ∧ (w.1, c w) ∈ e.target ∧ xw w ∈ U}
  have hc : ∀ w, (w.1, c w) ∈ e.target → ∀ (a : ι) (ha : a ∈ J) (hk : a ∉ K),
      A.charts.coord J ⟨a, ha⟩ (xw w) =
        t w a • w.2.1 ⟨a, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩⟩ := by
    intro w hw a ha hk
    have h1 := he (xw w) (e.map_target hw)
    have h2 : e (xw w) = (w.1, c w) := e.right_inv hw
    rw [h2] at h1
    exact (congrFun h1 ⟨a, Finset.mem_sdiff.2 ⟨ha, hk⟩⟩).symm
  have hmem : ∀ w ∈ W, (ew w, t w, xw w) ∈ VA.deform A I J := by
    rintro w ⟨hpos, htar, hU⟩
    have hnn : ∀ a, 0 ≤ t w a := by
      intro a
      by_cases hk : a ∈ K
      · rw [tK w a hk]
        exact (hpos _).le
      by_cases hf : a ∈ I \ K
      · rw [tF w a hf]
        exact (w.2.2.2 ⟨a, hf⟩).2
      simp only [t, dif_neg hk, dif_neg hf, le_refl]
    refine (VA.mem_deform A I J).2 ⟨hIJ, hUreg hU, hnn, t0 w, ?_, ?_⟩
    · intro a
      by_cases hk : a.val ∈ K
      · have hne : t w a.val ≠ 0 := by
          rw [tK w _ hk]
          exact (hpos _).ne'
        show _ = t w a.val • ew w ⟨a.val, Finset.mem_univ _⟩
        simp only [ew, dif_pos hk]
        rw [smul_inv_smul₀ hne]
      · show _ = t w a.val • ew w ⟨a.val, Finset.mem_univ _⟩
        simp only [ew, dif_neg hk]
        exact hc w htar a.val a.2 hk
    · have hKM : K ⊆ VA.positiveIndex (t w) := by
        intro a ha
        rw [VA.mem_positiveIndex, tK w a ha]
        exact hpos _
      have hMJ : VA.positiveIndex (t w) ⊆ J := by
        intro a ha
        rw [VA.mem_positiveIndex] at ha
        by_contra hJ
        rw [t0 w a (fun hI => hJ (hIJ hI))] at ha
        exact lt_irrefl _ ha
      have hz : xw w ∈ GA.extraZero A.charts (VA.positiveIndex (t w)) J := by
        intro a ha
        have hk : a.val ∉ K := fun hk => ha (hKM hk)
        rw [VA.mem_positiveIndex] at ha
        have h0 : t w a.val = 0 := le_antisymm (not_lt.1 ha) (hnn _)
        rw [hc w htar a.val a.2 hk, h0, zero_smul]
      exact ⟨(A.transitions.psi _ J hMJ ⟨xw w, hz⟩).val, hUfoot _ hU _ hKM hMJ hz,
        hMJ, hz, rfl⟩
  let f : ↥(VA.deform A I J) → P := fun z =>
    ((e z.val.2.2).1, fun a => z.val.1 ⟨a.val, Finset.mem_univ _⟩, fun a => z.val.2.1 a.val,
      fun a => ⟨z.val.2.1 a.val, VA.deform_nonneg A I J z a.val⟩)
  let V : Set ↥(VA.deform A I J) :=
    {z | z.val.2.2 ∈ e.source ∧ z.val.2.2 ∈ U ∧ ∀ a ∈ K, 0 < z.val.2.1 a}
  have htf : ∀ z, t (f z) = z.val.2.1 := by
    intro z
    funext a
    by_cases hk : a ∈ K
    · rw [tK _ a hk]
    by_cases hf : a ∈ I \ K
    · rw [tF _ a hf]
    have hI : a ∉ I := fun hI => hf (Finset.mem_sdiff.2 ⟨hI, hk⟩)
    rw [t0 _ a hI, VA.deform_time_zero A I J z hI]
  have hcf : ∀ z ∈ V, ((f z).1, c (f z)) = e z.val.2.2 := by
    intro z hz
    refine Prod.ext rfl ?_
    rw [he _ hz.1]
    funext a
    show t (f z) a.val • z.val.1 ⟨a.val, Finset.mem_univ _⟩ = _
    rw [htf]
    exact (VA.deform_coord A I J z ⟨a.val, (Finset.mem_sdiff.1 a.2).1⟩).symm
  have hxf : ∀ z ∈ V, xw (f z) = z.val.2.2 := by
    intro z hz
    show e.symm ((f z).1, c (f z)) = _
    rw [hcf z hz, e.left_inv hz.1]
  have hfW : ∀ z ∈ V, f z ∈ W := by
    intro z hz
    refine ⟨fun a => hz.2.2 _ a.2, ?_, ?_⟩
    · rw [hcf z hz]
      exact e.map_source hz.1
    · rw [hxf z hz]
      exact hz.2.1
  let g : P → ↥(VA.deform A I J) := fun w =>
    if h : w ∈ W then ⟨(ew w, t w, xw w), hmem w h⟩ else p
  have hg : ∀ w (h : w ∈ W), g w = ⟨(ew w, t w, xw w), hmem w h⟩ := fun w h => dif_pos h
  have hgV : ∀ w ∈ W, g w ∈ V := by
    intro w hw
    rw [hg w hw]
    refine ⟨e.map_target hw.2.1, hw.2.2, fun a ha => ?_⟩
    show 0 < t w a
    rw [tK w a ha]
    exact hw.1 _
  have hleft : ∀ z ∈ V, g (f z) = z := by
    intro z hz
    rw [hg _ (hfW z hz)]
    refine Subtype.ext (Prod.ext ?_ (Prod.ext (htf z) (hxf z hz)))
    funext a
    show ew (f z) a = z.val.1 a
    by_cases hk : a.val ∈ K
    · have hne : z.val.2.1 a.val ≠ 0 := (hz.2.2 _ hk).ne'
      simp only [ew, dif_pos hk]
      rw [htf, hxf z hz, VA.deform_coord A I J z ⟨a.val, hKJ hk⟩, inv_smul_smul₀ hne]
    · simp only [ew, dif_neg hk]
      rfl
  have hright : ∀ w ∈ W, f (g w) = w := by
    intro w hw
    rw [hg w hw]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show (e (xw w)).1 = w.1
      rw [show e (xw w) = (w.1, c w) from e.right_inv hw.2.1]
    · funext a
      have hk : a.val ∉ K := (Finset.mem_sdiff.1 a.2).2
      show ew w ⟨a.val, _⟩ = w.2.1 a
      simp only [ew, dif_neg hk]
    · funext a
      show t w a.val = w.2.2.1 a
      rw [tK w _ a.2]
    · funext a
      refine Subtype.ext ?_
      show t w a.val = (w.2.2.2 a).val
      rw [tF w _ a.2]
  have hxc : Continuous fun z : ↥(VA.deform A I J) => z.val.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have htc : ∀ a, Continuous fun z : ↥(VA.deform A I J) => z.val.2.1 a := fun a =>
    (continuous_apply a).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have htw : ∀ a, Continuous fun w : P => t w a := by
    intro a
    by_cases hk : a ∈ K
    · simp only [tK _ a hk]
      exact (continuous_apply _).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))
    by_cases hf : a ∈ I \ K
    · simp only [tF _ a hf]
      exact continuous_subtype_val.comp ((continuous_apply _).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have : (fun w : P => t w a) = fun _ => 0 := by
      funext w
      simp only [t, dif_neg hk, dif_neg hf]
    rw [this]
    exact continuous_const
  have hcc : Continuous fun w : P => (w.1, c w) := by
    refine continuous_fst.prod_mk (continuous_pi fun a => ?_)
    exact (htw _).smul ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
  have hVo : IsOpen V := by
    have h1 : IsOpen {z : ↥(VA.deform A I J) | ∀ a ∈ K, 0 < z.val.2.1 a} := by
      have : {z : ↥(VA.deform A I J) | ∀ a ∈ K, 0 < z.val.2.1 a} =
          ⋂ a ∈ K, {z | 0 < z.val.2.1 a} := by
        ext z
        simp
      rw [this]
      exact isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (htc a)
    exact (e.open_source.preimage hxc).inter ((hUo.preimage hxc).inter h1)
  have hWo : IsOpen W := by
    have h1 : IsOpen {w : P | ∀ a : ↥K, 0 < w.2.2.1 a} := by
      have : {w : P | ∀ a : ↥K, 0 < w.2.2.1 a} = ⋂ a : ↥K, {w | 0 < w.2.2.1 a} := by
        ext w
        simp
      rw [this]
      exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const
        ((continuous_apply a).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact h1.inter ((e.isOpen_inter_preimage_symm hUo).preimage hcc)
  have hfc : ContinuousOn f V := by
    refine ContinuousOn.prod ?_ (Continuous.continuousOn ?_)
    · exact continuous_fst.comp_continuousOn
        (e.continuousOn.comp hxc.continuousOn fun z hz => hz.1)
    · refine (continuous_pi fun a => ?_).prod_mk
        ((continuous_pi fun a => htc _).prod_mk
          (continuous_pi fun a => Continuous.subtype_mk (htc _) _))
      exact (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
  have hxwc : ContinuousOn xw W :=
    e.continuousOn_symm.comp hcc.continuousOn fun w hw => hw.2.1
  have hewc : ContinuousOn ew W := by
    refine continuousOn_pi.2 fun a => ?_
    by_cases hk : a.val ∈ K
    · simp only [ew, dif_pos hk]
      refine ContinuousOn.smul ((htw _).continuousOn.inv₀ fun w hw => ?_)
        ((A.charts.continuous_coord J _).comp_continuousOn hxwc)
      rw [tK w _ hk]
      exact (hw.1 _).ne'
    · simp only [ew, dif_neg hk]
      exact ((continuous_apply _).comp (continuous_fst.comp continuous_snd)).continuousOn
  have hgc : ContinuousOn g W := by
    rw [continuousOn_iff_continuous_restrict]
    have : W.restrict g = fun w : W => (⟨(ew w.1, t w.1, xw w.1), hmem w.1 w.2⟩ :
        ↥(VA.deform A I J)) := by
      funext w
      exact hg w.1 w.2
    rw [this]
    refine Continuous.subtype_mk ?_ _
    exact (continuousOn_iff_continuous_restrict.1 hewc).prod_mk
      (((continuous_pi htw).comp continuous_subtype_val).prod_mk
        (continuousOn_iff_continuous_restrict.1 hxwc))
  have hpV : p ∈ V := ⟨hxe, hxU, hKpos⟩
  refine ⟨{
    toFun := f
    invFun := g
    source := V
    target := W
    map_source' := hfW
    map_target' := hgV
    left_inv' := hleft
    right_inv' := hright
    open_source := hVo
    open_target := hWo
    continuousOn_toFun := hfc
    continuousOn_invFun := hgc }, hpV, fun z hz => ?_⟩
  exact ⟨hz.1, rfl, fun a => rfl, hz.2.2⟩

/-- A chart of `X_{I,J,A}` around every point, adapted to the boundary. -/
theorem exists_chart (hIJ : I ⊆ J) (n : ℕ) [NeZero n]
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ))
    (p : ↥(VA.deform A I J)) :
    ∃ φ : PartialHomeomorph ↥(VA.deform A I J) (EuclideanHalfSpace n), p ∈ φ.source ∧
      (∀ z ∈ φ.source, (φ z).1 0 = 0 ↔
        z ∈ VA.boundaryPart A I J ∪ ⋃ α ∈ I, VA.face A I J α) ∧
      ∃ S ∈ HA.tameModels n, ∀ z ∈ φ.source, z ∈ VA.boundaryPart A I J ↔ φ z ∈ S := by
  classical
  obtain ⟨K, hK⟩ : ∃ K, K = VA.positiveIndex p.val.2.1 := ⟨_, rfl⟩
  have hKI : K ⊆ I := hK ▸ VA.deform_positive_subset A I J p
  have hKJ : K ⊆ J := hKI.trans hIJ
  have hKpos : ∀ a ∈ K, 0 < p.val.2.1 a := fun a ha => by
    rw [hK] at ha
    exact VA.mem_positiveIndex.1 ha
  obtain ⟨y, hy, hfoot⟩ : ∃ y ∈ A.charts.reg K, GA.Foot A.transitions K J p.val.2.2 y := by
    subst hK
    exact VA.deform_posFoot A I J p
  obtain ⟨hxreg, hloc, -⟩ := A.lifts K J hKJ p.val.2.2 y hfoot hy
  obtain ⟨U, hUo, hxU, hUreg, hUfoot⟩ :=
    exists_regular_nbhd A J K p.val.2.2 y hy hfoot hxreg
  let k := (I \ K).card
  let σ : ↥(I \ K) ≃ Fin k := (I \ K).equivFin
  have hcard : (I \ K).card + K.card = I.card := Finset.card_sdiff_add_card_eq_card hKI
  have hdim : GA.dimE A.lab (Finset.univ \ K) + GA.dimE A.lab K =
      GA.dimE A.lab Finset.univ := Finset.sum_sdiff (Finset.subset_univ K)
  have hF : Module.finrank ℝ (GA.E A.lab (Finset.univ \ K)) =
      GA.dimE A.lab (Finset.univ \ K) := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort (Finset.univ \ K) fun a => A.lab.dim a
  have hface : ∀ z : ↥(VA.deform A I J), (∀ a ∈ K, 0 < z.val.2.1 a) →
      ∀ u : ↥(I \ K) → R0, (∀ a, (u a).val = z.val.2.1 a.val) →
        ((∃ i : Fin k, (u (σ.symm i)).1 = 0) ↔ z ∈ ⋃ α ∈ I, VA.face A I J α) := by
    intro z hz u hu
    simp only [mem_iUnion, VA.mem_face, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      rw [hu] at hi
      exact ⟨(σ.symm i).val, (Finset.mem_sdiff.1 (σ.symm i).2).1, hi⟩
    · rintro ⟨α, hα, h0⟩
      have hαK : α ∉ K := fun h => (hz α h).ne' h0
      refine ⟨σ ⟨α, Finset.mem_sdiff.2 ⟨hα, hαK⟩⟩, ?_⟩
      rw [σ.symm_apply_apply, hu]
      exact h0
  have hreindex : ∀ (u : ↥(I \ K) → R0), (fun a => u (σ.symm (σ a))) = u := fun u => by
    funext a
    rw [σ.symm_apply_apply]
  have hreindex' : ∀ (u : Fin k → R0), (fun i => u (σ (σ.symm i))) = u := fun u => by
    funext i
    rw [σ.apply_symm_apply]
  rcases hloc with ⟨m, hm, e, hxe, he⟩ | ⟨m, hm, e, hxe, _, he⟩
  · obtain ⟨ψ, hpψ, hψ⟩ := exists_param A I J hIJ p K hKI hKpos U hUo hxU hUreg hUfoot e hxe
      (fun z hz => (he z hz).1)
    let Z := VFC.Rn m × GA.E A.lab (Finset.univ \ K) × (↥K → ℝ)
    let Φ : (VFC.Rn m × GA.E A.lab (Finset.univ \ K) × (↥K → ℝ) × (↥(I \ K) → R0)) ≃ₜ
        ((Fin k → R0) × Z) :=
      { toFun := fun w => (fun i => w.2.2.2 (σ.symm i), (w.1, w.2.1, w.2.2.1))
        invFun := fun v => (v.2.1, v.2.2.1, v.2.2.2, fun a => v.1 (σ a))
        left_inv := fun w => by
          simp only [hreindex]
        right_inv := fun v => by
          simp only [hreindex']
          rfl
        continuous_toFun := by
          refine (continuous_pi fun i => (continuous_apply _).comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))).prod_mk ?_
          exact continuous_fst.prod_mk ((continuous_fst.comp continuous_snd).prod_mk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        continuous_invFun := by
          refine (continuous_fst.comp continuous_snd).prod_mk
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
              ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prod_mk
                (continuous_pi fun a => (continuous_apply _).comp continuous_fst))) }
    have hZ : Module.finrank ℝ Z = m + (GA.dimE A.lab (Finset.univ \ K) + K.card) := by
      rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, hF,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hsum : k + (m + (GA.dimE A.lab (Finset.univ \ K) + K.card)) = n := by
      simp only [k]
      omega
    obtain ⟨Θ, hΘs, hΘ⟩ := interiorCorner k _ n hsum Z hZ
    refine ⟨(ψ.trans Φ.toPartialHomeomorph).trans Θ, ?_, ?_⟩
    · simp [PartialHomeomorph.trans_source, hΘs, hpψ]
    have hsrc : ∀ z ∈ ((ψ.trans Φ.toPartialHomeomorph).trans Θ).source, z ∈ ψ.source := by
      intro z hz
      rw [PartialHomeomorph.trans_source, PartialHomeomorph.trans_source] at hz
      exact hz.1.1
    have hbd : ∀ z ∈ ψ.source, z ∉ VA.boundaryPart A I J := fun z hz =>
      (he _ (hψ z hz).1).2
    refine ⟨fun z hz => ?_, ∅, Or.inl rfl, fun z hz => ?_⟩
    · have hz' := hsrc z hz
      obtain ⟨-, -, hu, hpos⟩ := hψ z hz'
      show (Θ (Φ (ψ z))).1 0 = 0 ↔ _
      rw [hΘ, mem_union]
      exact (hface z hpos _ hu).trans (or_iff_right (hbd z hz')).symm
    · exact iff_of_false (hbd z (hsrc z hz)) (Set.not_mem_empty _)
  · obtain ⟨ψ, hpψ, hψ⟩ := exists_param A I J hIJ p K hKI hKpos U hUo hxU hUreg hUfoot e hxe
      (fun z hz => (he z hz).1)
    let Z := VFC.Rn m × GA.E A.lab (Finset.univ \ K) × (↥K → ℝ)
    let Φ : ((R0 × VFC.Rn m) × GA.E A.lab (Finset.univ \ K) × (↥K → ℝ) × (↥(I \ K) → R0)) ≃ₜ
        ((R0 × (Fin k → R0)) × Z) :=
      { toFun := fun w => ((w.1.1, fun i => w.2.2.2 (σ.symm i)), (w.1.2, w.2.1, w.2.2.1))
        invFun := fun v => ((v.1.1, v.2.1), v.2.2.1, v.2.2.2, fun a => v.1.2 (σ a))
        left_inv := fun w => by
          simp only [hreindex, Prod.mk.eta]
        right_inv := fun v => by
          simp only [hreindex', Prod.mk.eta]
        continuous_toFun := by
          have h1 : Continuous fun w : (R0 × VFC.Rn m) × GA.E A.lab (Finset.univ \ K) ×
              (↥K → ℝ) × (↥(I \ K) → R0) => w.2.2.2 :=
            continuous_snd.comp (continuous_snd.comp continuous_snd)
          refine ((continuous_fst.comp continuous_fst).prod_mk
            (continuous_pi fun i => (continuous_apply _).comp h1)).prod_mk ?_
          exact (continuous_snd.comp continuous_fst).prod_mk
            ((continuous_fst.comp continuous_snd).prod_mk
              (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        continuous_invFun := by
          refine ((continuous_fst.comp continuous_fst).prod_mk
            (continuous_fst.comp continuous_snd)).prod_mk
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prod_mk
              ((continuous_snd.comp (continuous_snd.comp continuous_snd)).prod_mk
                (continuous_pi fun a => (continuous_apply _).comp
                  (continuous_snd.comp continuous_fst)))) }
    have hZ : Module.finrank ℝ Z = m + (GA.dimE A.lab (Finset.univ \ K) + K.card) := by
      rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, hF,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hsum : k + 1 + (m + (GA.dimE A.lab (Finset.univ \ K) + K.card)) = n := by
      simp only [k]
      omega
    obtain ⟨Θ, hΘs, hΘ, S, hS, hΘS⟩ := boundaryCorner k _ n hsum Z hZ
    refine ⟨(ψ.trans Φ.toPartialHomeomorph).trans Θ, ?_, ?_⟩
    · simp [PartialHomeomorph.trans_source, hΘs, hpψ]
    have hsrc : ∀ z ∈ ((ψ.trans Φ.toPartialHomeomorph).trans Θ).source, z ∈ ψ.source := by
      intro z hz
      rw [PartialHomeomorph.trans_source, PartialHomeomorph.trans_source] at hz
      exact hz.1.1
    have hbd : ∀ z ∈ ψ.source, z ∈ VA.boundaryPart A I J ↔ (ψ z).1.1.1 = 0 := fun z hz => by
      rw [(hψ z hz).2.1]
      exact (he _ (hψ z hz).1).2
    refine ⟨fun z hz => ?_, S, hS, fun z hz => ?_⟩
    · have hz' := hsrc z hz
      obtain ⟨-, -, hu, hpos⟩ := hψ z hz'
      show (Θ (Φ (ψ z))).1 0 = 0 ↔ _
      rw [hΘ, mem_union]
      exact or_congr (hbd z hz').symm (hface z hpos _ hu)
    · exact (hbd z (hsrc z hz)).trans (hΘS (Φ (ψ z)))

/-- Pardon, Lemma 4.3.1: `X_{I,J,A}` is a manifold with boundary and the atlas boundary part is
a tame piece of its boundary. -/
theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (I J : Finset ι), I ⊆ J → ∀ (n : ℕ) [NeZero n],
      (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ) →
      ∃ c : ChartedSpace (EuclideanHalfSpace n) ↥(VA.deform A I J),
        letI := c
        HA.boundaryPoints n ↥(VA.deform A I J) =
          VA.boundaryPart A I J ∪ ⋃ α ∈ I, VA.face A I J α ∧
        HA.IsTameBoundarySubmanifold n ↥(VA.deform A I J) (VA.boundaryPart A I J) := by
  intro X _ _ _ ι _ _ d A I J hIJ n _ hn
  choose φ hmem hbd S hS hN using exists_chart A I J hIJ n hn
  letI c : ChartedSpace (EuclideanHalfSpace n) ↥(VA.deform A I J) :=
    { atlas := Set.range φ
      chartAt := φ
      mem_chart_source := hmem
      chart_mem_atlas := fun x => mem_range_self x }
  refine ⟨c, ?_⟩
  have hint : HA.interiorPoints n ↥(VA.deform A I J) =
      (VA.boundaryPart A I J ∪ ⋃ α ∈ I, VA.face A I J α)ᶜ := by
    ext x
    constructor
    · rintro ⟨f, hf, hx, hpos⟩ hB
      obtain ⟨y, rfl⟩ : f ∈ Set.range φ := hf
      rw [← hbd y x hx] at hB
      exact hpos.ne' hB
    · intro hx
      exact ⟨φ x, mem_range_self x, hmem x,
        lt_of_le_of_ne (φ x x).2 fun h => hx ((hbd x x (hmem x)).1 h.symm)⟩
  have hb : HA.boundaryPoints n ↥(VA.deform A I J) =
      VA.boundaryPart A I J ∪ ⋃ α ∈ I, VA.face A I J α := by
    unfold HA.boundaryPoints
    rw [hint, compl_compl]
  refine ⟨hb, ?_, VA.isClosed_boundaryPart A I J, fun x => ?_⟩
  · rw [hb]
    exact subset_union_left
  · exact ⟨φ x, mem_range_self x, hmem x, (φ x).source, (φ x).open_source, hmem x,
      Subset.rfl, S x, hS x, hN x⟩

end ImplicitAtlas.Impl.Full.VA.DeformationCharts
end
