import ImplicitAtlas.Impl.Full.XP.Completion.PCPurity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCCharts.Duality
import ImplicitAtlas.Impl.Full.XP.Completion.PCCharts.Homotopy

/-!
# The slice `{t = 1 on I}` of the deformation space (Pardon, Lemma 4.3.2)

The slice is `E_{A ∖ I} × X_I^reg`: a topological manifold without boundary of dimension
`d + dim E_A`; near the support over a point its inclusion into the deformation space induces
isomorphisms on relative homology.
-/

open CategoryTheory CategoryTheory.Limits Set Topology Metric
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

open ImplicitAtlas.Impl.Full.XP.Completion.PCPurity
  (eq_zero_of_isZero isZero_of_support_empty tri_first tri_second tri_comp level_incl_bij
    normalMap normalMap_bij paramSet posSet supp_feet)
open ImplicitAtlas.Full.HA.Impl.ReliefConvention (EucCharts)

attribute [local instance 2000] ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.t2_normed

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I : Finset ι)

/-- The deformation parameters on the slice. -/
def tone (a : ι) : ℝ := if a ∈ I then 1 else 0

theorem slice_t (s : ↥(PhaseOne.chartSlice A I)) : s.val.val.2.1 = tone I := by
  funext a
  unfold tone
  split_ifs with h
  · exact s.2 a h
  · exact s.val.property.2.2.2.1 a h

theorem positiveIndex_tone : positiveIndex (tone I) = I := by
  ext a
  rw [mem_positiveIndex]
  unfold tone
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_pos⟩
  · exact ⟨fun h0 => (lt_irrefl _ h0).elim, fun h' => (h h').elim⟩

/-- The free obstruction coordinates of the slice. -/
abbrev Out : Type := (a : {a : ι // a ∉ I}) → VFC.Rn (A.charts.dim a.val)

/-- The point of the slice with regular coordinate `y` and free coordinates `w`. -/
def slicePoint (y : A.charts.space I) (hy : y ∈ A.charts.reg I) (w : Out A I) :
    ↥(PhaseOne.chartSlice A I) :=
  ⟨⟨(fun a => if h : a ∈ I then A.charts.coord I ⟨a, h⟩ y else w ⟨a, h⟩, tone I, y), by
    refine ⟨Finset.Subset.refl _, hy, fun a => ?_, fun a ha => ?_, fun a => ?_, ?_⟩
    · show 0 ≤ tone I a
      unfold tone
      split_ifs <;> norm_num
    · exact if_neg ha
    · show A.charts.coord I a y = tone I a.val • (if h : a.val ∈ I then
        A.charts.coord I ⟨a.val, h⟩ y else w ⟨a.val, h⟩)
      rw [dif_pos a.2]
      unfold tone
      rw [if_pos a.2, one_smul]
    · have : ∀ P : Finset ι, P = I →
          ∃ y1 ∈ A.charts.reg P, Foot A.charts A.transitions P I y y1 := by
        rintro P rfl
        exact ⟨y, hy, (A.valid.1.1 _ y y).2 rfl⟩
      exact this _ (positiveIndex_tone I)⟩, fun a ha => if_pos ha⟩

theorem slicePoint_eq (s : ↥(PhaseOne.chartSlice A I)) (y : A.charts.space I)
    (hy : y ∈ A.charts.reg I) (h : y = s.val.val.2.2) (w : Out A I)
    (hw : ∀ a : {a : ι // a ∉ I}, w a = s.val.val.1 a.val) : slicePoint A I y hy w = s := by
  subst h
  refine Subtype.ext (Subtype.ext (Prod.ext (funext fun a => ?_)
    (Prod.ext (slice_t A I s).symm rfl)))
  show (if h : a ∈ I then A.charts.coord I ⟨a, h⟩ s.val.val.2.2 else w ⟨a, h⟩) = s.val.val.1 a
  split_ifs with h
  · have e := s.val.property.2.2.2.2.1 ⟨a, h⟩
    rw [e, s.2 a h, one_smul]
  · exact hw ⟨a, h⟩

theorem t2_slice : T2Space ↥(PhaseOne.chartSlice A I) := by
  haveI := A.charts.haus I
  infer_instance

/-- The slice is a manifold without boundary of dimension `d + dim E_A`. -/
theorem slice_charts :
    EucCharts (d + ∑ a : ι, (A.charts.dim a : ℤ)).toNat ↥(PhaseOne.chartSlice A I) := by
  intro s0
  haveI := A.charts.haus I
  haveI := t2_slice A I
  have hy0 := s0.val.property.2.1
  obtain ⟨_, m', hm', e, hys, _⟩ := A.valid.2.2.1 I I s0.val.val.2.2 s0.val.val.2.2
    ((A.valid.1.1 _ _ _).2 rfl) hy0
  haveI : IsEmpty ↥(I \ I) := ⟨fun a => (Finset.mem_sdiff.mp a.2).2 (Finset.mem_sdiff.mp a.2).1⟩
  have hsub : ∀ z : Obs A.charts.dim (I \ I), z = 0 := fun z => Subsingleton.elim _ _
  let O : Set (VFC.Rn m') := {v | (v, (0 : Obs A.charts.dim (I \ I))) ∈ e.target ∧
    e.symm (v, 0) ∈ A.charts.reg I}
  have hO : IsOpen O :=
    (e.isOpen_inter_preimage_symm (A.valid.2.1 I)).preimage
      (continuous_id.prod_mk continuous_const)
  let Sloc : Set ↥(PhaseOne.chartSlice A I) := {s | s.val.val.2.2 ∈ e.source}
  have cy : Continuous fun s : ↥(PhaseOne.chartSlice A I) => s.val.val.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hSloc : IsOpen Sloc := e.open_source.preimage cy
  have h2 : ∀ y : A.charts.space I, e y = ((e y).1, 0) := fun y => Prod.ext rfl (hsub _)
  have hin : ∀ s : ↥Sloc, (e s.1.val.val.2.2).1 ∈ O := by
    intro s
    refine ⟨?_, ?_⟩
    · rw [← h2]
      exact e.map_source s.2
    · rw [← h2, e.left_inv s.2]
      exact s.1.val.property.2.1
  have cz : Continuous fun p : ↥O × Out A I => e.symm (p.1.1, 0) :=
    e.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_const) (fun p => p.1.2.1)
  let e0 : ↥Sloc ≃ₜ ↥O × Out A I :=
    { toFun := fun s => (⟨(e s.1.val.val.2.2).1, hin s⟩, fun a => s.1.val.val.1 a.val)
      invFun := fun p => ⟨slicePoint A I (e.symm (p.1.1, 0)) p.1.2.2 p.2, e.map_target p.1.2.1⟩
      left_inv := fun s => by
        have h3 : e.symm ((e s.1.val.val.2.2).1, 0) = s.1.val.val.2.2 := by
          rw [← h2, e.left_inv s.2]
        exact Subtype.ext (slicePoint_eq A I s.1 (e.symm ((e s.1.val.val.2.2).1, 0))
          (by rw [h3]; exact s.1.val.property.2.1) h3 _ fun _ => rfl)
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (funext fun a => dif_neg a.2)
        show (e (e.symm (p.1.1, 0))).1 = p.1.1
        rw [e.right_inv p.1.2.1]
      continuous_toFun := by
        refine Continuous.prod_mk (Continuous.subtype_mk (continuous_fst.comp
          (e.continuousOn.comp_continuous (cy.comp continuous_subtype_val) (fun s => s.2))) _)
          (continuous_pi fun a => ?_)
        exact (continuous_apply a.val).comp (continuous_fst.comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_pi fun a => ?_).prod_mk (continuous_const.prod_mk cz)) _) _) _
        by_cases h : a ∈ I
        · simp only [dif_pos h]
          exact (A.charts.continuous_coord I ⟨a, h⟩).comp cz
        · simp only [dif_neg h]
          exact (continuous_apply (⟨a, h⟩ : {a : ι // a ∉ I})).comp continuous_snd }
  -- the dimension count
  have fr : Module.finrank ℝ (Out A I) = ∑ a : {a : ι // a ∉ I}, A.charts.dim a.val := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun a _ => finrank_euclideanSpace_fin
  have hsum : (m' : ℤ) + ∑ a : {a : ι // a ∉ I}, (A.charts.dim a.val : ℤ) =
      d + ∑ a : ι, (A.charts.dim a : ℤ) := by
    rw [hm', add_assoc, ← Finset.sum_add_sum_compl I (fun a => (A.charts.dim a : ℤ))]
    congr 2
    exact (Finset.sum_subtype Iᶜ (fun a => Finset.mem_compl) fun a => (A.charts.dim a : ℤ)).symm
  have hn : (d + ∑ a : ι, (A.charts.dim a : ℤ)).toNat =
      m' + ∑ a : {a : ι // a ∉ I}, A.charts.dim a.val := by
    rw [← hsum]
    have : (m' : ℤ) + ∑ a : {a : ι // a ∉ I}, (A.charts.dim a.val : ℤ) =
        ((m' + ∑ a : {a : ι // a ∉ I}, A.charts.dim a.val : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [this, Int.toNat_natCast]
  have L : EuclideanSpace ℝ (Fin (d + ∑ a : ι, (A.charts.dim a : ℤ)).toNat) ≃L[ℝ]
      (VFC.Rn m' × Out A I) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin, fr, hn])
  let s1 : ↥Sloc := ⟨s0, hys⟩
  let p1 := e0 s1
  let q0 : VFC.Rn m' × Out A I := (p1.1.1, p1.2)
  have hopen' : IsOpen (L ⁻¹' (O ×ˢ (Set.univ : Set (Out A I)))) :=
    (hO.prod isOpen_univ).preimage L.continuous
  have mem : L.symm q0 ∈ L ⁻¹' (O ×ˢ (Set.univ : Set (Out A I))) := by
    show L (L.symm q0) ∈ O ×ˢ (Set.univ : Set (Out A I))
    rw [L.apply_symm_apply]
    exact ⟨p1.1.2, trivial⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen' _ mem
  let φ := PartialHomeomorph.univBall (L.symm q0) r
  have hφs : φ.source = Set.univ := PartialHomeomorph.univBall_source _ _
  have hφ : IsOpenEmbedding φ := φ.to_isOpenEmbedding hφs
  have hφb : ∀ x, φ x ∈ ball (L.symm q0) r := fun x => by
    rw [← PartialHomeomorph.univBall_target (L.symm q0) hr]
    exact φ.map_source (by rw [hφs]; trivial)
  have hg : IsOpenEmbedding fun x => L (φ x) := L.toHomeomorph.isOpenEmbedding.comp hφ
  have hgO : ∀ x, (L (φ x)).1 ∈ O := fun x => (hball (hφb x)).1
  let h : EuclideanSpace ℝ (Fin (d + ∑ a : ι, (A.charts.dim a : ℤ)).toNat) → ↥O × Out A I :=
    fun x => (⟨(L (φ x)).1, hgO x⟩, (L (φ x)).2)
  have hh : IsOpenEmbedding h :=
    (IsOpenEmbedding.of_comp_iff h
      (hO.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)).mp hg
  refine ⟨⟨fun x => (e0.symm (h x)).val,
    continuous_subtype_val.comp (e0.symm.continuous.comp hh.continuous)⟩,
    hSloc.isOpenEmbedding_subtypeVal.comp (e0.symm.isOpenEmbedding.comp hh), ?_⟩
  have h0 : L (φ 0) = q0 := by
    show L (PartialHomeomorph.univBall (L.symm q0) r 0) = q0
    rw [PartialHomeomorph.univBall_apply_zero, L.apply_symm_apply]
  have h1 : h 0 = p1 := by
    have h1a : (h 0).1 = p1.1 :=
      Subtype.ext (show (L (φ 0)).1 = q0.1 from congrArg Prod.fst h0)
    have h1b : (h 0).2 = p1.2 := show (L (φ 0)).2 = q0.2 from congrArg Prod.snd h0
    exact Prod.ext h1a h1b
  show (e0.symm (h 0)).val = s0
  rw [h1]
  exact congrArg Subtype.val (e0.symm_apply_apply s1)

/-- The slice inclusion is an isomorphism on stalks. -/
theorem stalk_bij (x : X) (q : ℕ) :
    Function.Bijective (pm (R := ℚ)
      (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ (PhaseOne.sliceIncl A I)
      (fun _ h => h) q) := by
  haveI := A.charts.haus I
  by_cases hx : x ∈ PhaseOne.regularFoot A I
  swap
  · have hS : deformationSupport A I I ⟨{x}, isCompact_singleton⟩ = ∅ :=
      eq_empty_of_forall_not_mem fun p hp => hx (supp_feet A hp).1
    have z1 := isZero_of_support_empty
      (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I ⟨{x}, isCompact_singleton⟩)
      (by rw [hS, preimage_empty]) q
    have z2 := isZero_of_support_empty
      (deformationSupport A I I ⟨{x}, isCompact_singleton⟩) hS q
    exact ⟨fun a b _ => by rw [eq_zero_of_isZero z1 a, eq_zero_of_isZero z1 b],
      fun y => ⟨0, by rw [map_zero, eq_zero_of_isZero z2 y]⟩⟩
  obtain ⟨n, W, _, hW, hS, hch⟩ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.proved A I I
      (Finset.Subset.refl I)).2 x hx hx
  obtain ⟨O, hO, hO0, h, hh⟩ := hch I (Finset.Subset.refl I) hx
  let W' : Set ↥(PhaseOne.chartSlice A I) := PhaseOne.sliceIncl A I ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (PhaseOne.sliceIncl A I).continuous
  have hpos : ∀ w : ↥W', PhaseOne.sliceIncl A I w.1 ∈ W ∩ posSet A I I I := fun w =>
    ⟨w.2, fun a ha => by
      show 0 < w.1.val.val.2.1 a
      rw [w.1.2 a ha]
      exact one_pos⟩
  let f : C(↥W', ↥(W ∩ posSet A I I I)) :=
    ⟨fun w => ⟨PhaseOne.sliceIncl A I w.1, hpos w⟩,
      Continuous.subtype_mk ((PhaseOne.sliceIncl A I).continuous.comp continuous_subtype_val) _⟩
  let g : C(↥W', Fin n → ℝ) := (normalMap A (Q' := I) (Finset.Subset.refl I) h).comp f
  have ht : ∀ w : ↥W', (h ⟨(f w).1, (f w).2⟩).val.2 = tone I := fun w =>
    (hh _).1.trans (slice_t A I w.1)
  have htone : (∀ a, 0 ≤ tone I a) ∧ (∀ a ∉ I, tone I a = 0) ∧ ∀ a ∈ I, 0 < tone I a := by
    refine ⟨fun a => ?_, fun a ha => if_neg ha, fun a ha => ?_⟩
    · unfold tone
      split_ifs <;> norm_num
    · unfold tone
      rw [if_pos ha]
      exact one_pos
  let O1 : Set (Fin n → ℝ) := {v | (v, tone I) ∈ O}
  have hO1 : IsOpen O1 := hO.preimage (continuous_id.prod_mk continuous_const)
  have hg1 : ∀ w : ↥W', g w ∈ O1 := fun w => by
    have h1 := (h ⟨(f w).1, (f w).2⟩).2.1
    have e : (h ⟨(f w).1, (f w).2⟩).val = (g w, tone I) := Prod.ext rfl (ht w)
    rwa [e] at h1
  let z : ↥O1 → ↥(O ∩ paramSet I I n) := fun v => ⟨(v.1, tone I), v.2, htone⟩
  have hz : ∀ v : ↥O1, ∀ a ∈ I, (h.symm (z v)).val.val.2.1 a = 1 := by
    intro v a ha
    have e : (h.symm (z v)).val.val.2.1 = tone I := by
      rw [← (hh _).1, h.apply_symm_apply]
    rw [e]
    exact if_pos ha
  let e1 : ↥W' ≃ₜ ↥O1 :=
    { toFun := fun w => ⟨g w, hg1 w⟩
      invFun := fun v => ⟨⟨(h.symm (z v)).val, hz v⟩, (h.symm (z v)).2.1⟩
      left_inv := fun w => by
        have e0 : z ⟨g w, hg1 w⟩ = h ⟨(f w).1, (f w).2⟩ :=
          Subtype.ext (Prod.ext rfl (ht w).symm)
        have e : h.symm (z ⟨g w, hg1 w⟩) = ⟨(f w).1, (f w).2⟩ :=
          (congrArg h.symm e0).trans (h.symm_apply_apply _)
        refine Subtype.ext (Subtype.ext ?_)
        show (h.symm (z ⟨g w, hg1 w⟩)).val = PhaseOne.sliceIncl A I w.1
        rw [e]
        rfl
      right_inv := fun v => by
        refine Subtype.ext ?_
        show (h (h.symm (z v))).val.1 = v.1
        rw [h.apply_symm_apply]
      continuous_toFun := g.continuous.subtype_mk _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp (h.symm.continuous.comp
          (Continuous.subtype_mk (continuous_subtype_val.prod_mk continuous_const) _))) _) _ }
  have hg : IsOpenEmbedding g := hO1.isOpenEmbedding_subtypeVal.comp e1.isOpenEmbedding
  have h0range : (0 : Fin n → ℝ) ∈ range g := by
    have h0 : (0 : Fin n → ℝ) ∈ O1 := hO0 (tone I) htone.1 htone.2.1 htone.2.2
    exact ⟨e1.symm ⟨0, h0⟩, congrArg Subtype.val (e1.apply_symm_apply ⟨0, h0⟩)⟩
  let A0 : Set ↥W' := Subtype.val ⁻¹'
    (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ
  have hA : A0 = g ⁻¹' {0}ᶜ := by
    ext w
    exact not_congr (hh ⟨(f w).1, (f w).2⟩).2
  have mg : MapsTo g A0 ({0}ᶜ : Set (Fin n → ℝ)) := fun w hw => by
    rw [hA] at hw
    exact hw
  have b1 : Function.Bijective (pm (R := ℚ) A0 ({0}ᶜ : Set (Fin n → ℝ)) g mg q) :=
    emb_bij (R := ℚ) g hg {0} isClosed_singleton (singleton_subset_iff.2 h0range) A0 hA mg q
  have b2 := normalMap_bij A (Finset.Subset.refl I) (Finset.Subset.refl I) hO hO0 h hh q
  have mf : MapsTo f A0 (Subtype.val ⁻¹'
      (deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ) := fun _ h => h
  have bf : Function.Bijective (pm (R := ℚ) A0 (Subtype.val ⁻¹'
      (deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ) f mf q) :=
    tri_first b2 b1 (fun _ => rfl)
  have b3 := level_incl_bij A hx hW hS hch I (Finset.Subset.refl _) hx q
  let incl : C(↥W', ↥(PhaseOne.chartSlice A I)) := ⟨Subtype.val, continuous_subtype_val⟩
  have mincl : MapsTo incl A0
      (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ :=
    fun _ h => h
  have b4 : Function.Bijective (pm (R := ℚ) A0
      (PhaseOne.sliceIncl A I ⁻¹' deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ
      incl mincl q) :=
    emb_bij (R := ℚ) incl hW'.isOpenEmbedding_subtypeVal _
      ((ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.isClosed_support A I I _).preimage
        (PhaseOne.sliceIncl A I).continuous)
      (fun p hp => ⟨⟨p, hS hp⟩, rfl⟩) A0 rfl mincl q
  let H : C(↥W', ↥(deformation A I I)) := (PhaseOne.sliceIncl A I).comp incl
  have mH : MapsTo H A0 (deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have bH : Function.Bijective (pm (R := ℚ) A0
      (deformationSupport A I I ⟨{x}, isCompact_singleton⟩)ᶜ H mH q) :=
    tri_comp bf b3 (fun _ => rfl)
  exact tri_second b4 bH (fun _ => rfl)

/-- The relative homology of the slice vanishes in high degrees. -/
theorem slice_vanish (n : ℕ) (hn : EucCharts n ↥(PhaseOne.chartSlice A I))
    (Z : Set ↥(PhaseOne.chartSlice A I)) (hZ : IsClosed Z) (q : ℕ) (hq : 2 * n + 2 ≤ q) :
    IsZero ((singularPair ℚ Zᶜ).homology q) := by
  haveI := t2_slice A I
  refine ImplicitAtlas.Impl.Full.XP.Completion.PCPurityHigh.proved n
    ↥(PhaseOne.chartSlice A I) (fun p => ?_) Z hZ q hq
  obtain ⟨ψ, hψ, h0⟩ := hn p
  refine ⟨range ψ, Set.univ, ∅, hψ.isOpen_range, ⟨0, h0⟩, isOpen_univ, ⟨?_⟩⟩
  have e : ↥(range ψ) ≃ₜ EuclideanSpace ℝ (Fin n) := (Homeomorph.ofIsEmbedding ψ hψ.isEmbedding).symm
  have f : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have g : (Fin n → ℝ) ≃ₜ
      ↥((Set.univ : Set (Fin n → ℝ)) ∩ {v | ∀ i ∈ (∅ : Set (Fin n)), 0 ≤ v i}) :=
    (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))
  exact (e.trans f).trans g

end ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

end
