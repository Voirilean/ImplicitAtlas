import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Cover

/-! The global sheet of the slice over a neighbourhood of the diagonal support, and the resulting
description of the local homology of the slice. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

theorem exists_sheet (hIJ : I ⊆ J) (x : X) (hxI : x ∈ A.regularImage I)
    (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary) :
    ∃ (W : Set (A.charts.space I)) (_ : IsOpen W)
      (lam : C({w : Slice A I I | slicePoint A I I w ∈ W}, Slice A I J)),
      (∀ w ∈ zset A I I x, slicePoint A I I w ∈ W) ∧ (∀ w, piS A I J hIJ (lam w) = w.val) ∧
      (∀ g w, lam (epsOn A I J I g W w) = epsS A I J J g (lam w)) ∧
      (∀ (g : GA.Gamma A.lab (J \ I)) (n : ℕ),
        (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) →
          Acts R (Subtype.val ⁻¹' (zset A I I x)ᶜ) (epsOn A I J I g W)
            (mapsTo_epsOn A I J I g W x) n (obsC R A.lab (J \ I) g)) := by
  obtain ⟨y, hy, _⟩ := id hxI
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = d + (GA.dimE A.lab I : ℤ) :=
    ⟨_, Int.toNat_of_nonneg (A.regular_dimension I y hy).1⟩
  have hfin : (zset A I I x).Finite := finite_slice_supp A I I x
  have := hfin.fintype
  -- disjoint neighbourhoods of the finitely many support points
  haveI := A.charts.hausdorff I
  obtain ⟨T, hT, hTd⟩ := (hfin.image (slicePoint A I I)).t2_separation
  have hN : ∀ z : zset A I I x, ∃ N : Nbhd A I J hIJ m (slicePoint A I I z.val),
      ∀ v ∈ N.V, ∀ hv : v ∈ GA.extraZero A.charts I J,
        (A.transitions.psi I J hIJ ⟨v, hv⟩).val ∈ T (slicePoint A I I z.val) := by
    intro z
    obtain ⟨N⟩ := exists_nbhd A I J hIJ x hxJ hb m hm z.val z.property
    have hc : Continuous fun p : GA.extraZero A.charts I J =>
        (A.transitions.psi I J hIJ p).val :=
      continuous_subtype_val.comp (A.transitions.cont I J hIJ)
    obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 ((hT (slicePoint A I I z.val)).2.preimage hc)
    have hvW : N.v ∈ W := by
      have h1 : (⟨N.v, N.zero⟩ : GA.extraZero A.charts I J) ∈
          (fun p => (A.transitions.psi I J hIJ p).val) ⁻¹' T (slicePoint A I I z.val) := by
        show (A.transitions.psi I J hIJ ⟨N.v, N.zero⟩).val ∈ T (slicePoint A I I z.val)
        rw [N.foot]
        exact (hT _).1
      rw [← hW] at h1
      exact h1
    refine ⟨{ N with
      V := N.V ∩ W
      isOpen := N.isOpen.inter hWo
      sub := inter_subset_left.trans N.sub
      mem := ⟨N.mem, hvW⟩
      reg := fun y hy => N.reg hy.1
      regfoot := fun y hy => N.regfoot y hy.1
      free := fun g hg y hy hgy => N.free g hg y hy.1 hgy.1 }, fun v hv hvz => ?_⟩
    have h1 : (⟨v, hvz⟩ : GA.extraZero A.charts I J) ∈ Subtype.val ⁻¹' W := hv.2
    rw [hW] at h1
    exact h1
  choose N hNT using hN
  -- the footprint map is injective on the union of the neighbourhoods
  let V : Set (A.charts.space J) := ⋃ z, (N z).V
  have hVo : IsOpen V := isOpen_iUnion fun z => (N z).isOpen
  have huniq : ∀ (z z' : zset A I I x) (p : A.charts.space I),
      p ∈ T (slicePoint A I I z.val) → p ∈ T (slicePoint A I I z'.val) → z = z' := by
    intro z z' p h1 h2
    have e : slicePoint A I I z.val = slicePoint A I I z'.val := by
      by_contra hne
      exact (hTd (mem_image_of_mem _ z.property) (mem_image_of_mem _ z'.property) hne).le_bot
        ⟨h1, h2⟩
    exact Subtype.ext (zset_point_injective A I x _ _ z.property z'.property e)
  let f : {p : GA.extraZero A.charts I J | p.val ∈ V} → A.charts.space I :=
    fun p => (A.transitions.psi I J hIJ p.val).val
  have hfc : Continuous f :=
    continuous_subtype_val.comp ((A.transitions.cont I J hIJ).comp continuous_subtype_val)
  have hfo : IsOpenMap f := by
    have h1 : IsOpen {p : GA.extraZero A.charts I J | p.val ∈ V} :=
      hVo.preimage continuous_subtype_val
    exact ((A.charts.foot_open I J hIJ).isOpenMap_subtype_val.comp
      (A.transitions.opn I J hIJ)).comp h1.isOpenMap_subtype_val
  have hfi : Function.Injective f := by
    intro p q h
    obtain ⟨z, hz⟩ := mem_iUnion.1 p.property
    obtain ⟨z', hz'⟩ := mem_iUnion.1 q.property
    have h1 := hNT z _ hz p.val.property
    have h2 := hNT z' _ hz' q.val.property
    change f p ∈ T (slicePoint A I I z.val) at h1
    change f q ∈ T (slicePoint A I I z'.val) at h2
    rw [← h] at h2
    obtain rfl := huniq z z' _ h1 h2
    obtain ⟨g, hg, hact⟩ := (A.transitions.orbit I J hIJ p.val q.val).1 (Subtype.ext h)
    have hg1 : g = 1 := (N z).free g hg _ hz (by rw [hact]; exact hz')
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hact, hg1, A.charts.act_one]
  let e0 := Equiv.ofInjective f hfi
  let h0 : {p : GA.extraZero A.charts I J | p.val ∈ V} ≃ₜ range f :=
    { e0 with
      continuous_toFun := hfc.subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro U hU
        show IsOpen (e0.symm ⁻¹' U)
        rw [← e0.image_eq_preimage]
        have e : e0 '' U = Subtype.val ⁻¹' (f '' U) := by
          ext w
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, haw⟩
            exact ⟨a, ha, Subtype.ext haw⟩
        rw [e]
        exact (hfo U hU).preimage continuous_subtype_val }
  have h0f : ∀ a, (h0 a).val = f a := fun _ => rfl
  have h0s : ∀ w : range f, f (h0.symm w) = w.val := fun w => by
    rw [← h0f, h0.apply_symm_apply]
  have hWo : IsOpen (range f) := hfo.isOpen_range
  let lam0 : range f → A.charts.space J := fun w => (h0.symm w).val.val
  have hl0 : Continuous lam0 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp h0.symm.continuous)
  have hmem : ∀ w : {w : Slice A I I | slicePoint A I I w ∈ range f},
      (w.val.val.val.1, w.val.val.val.2.1, lam0 ⟨_, w.property⟩) ∈ VA.deform A I J := by
    intro w
    obtain ⟨z, hz⟩ := mem_iUnion.1 (h0.symm ⟨_, w.property⟩).property
    exact lift_mem A I J hIJ w.val _ (h0.symm ⟨_, w.property⟩).val.property ((N z).reg hz)
      (h0s ⟨_, w.property⟩)
  have hpc : Continuous fun w : {w : Slice A I I | slicePoint A I I w ∈ range f} =>
      (⟨slicePoint A I I w.val, w.property⟩ : range f) :=
    ((continuous_slicePoint A I I).comp continuous_subtype_val).subtype_mk _
  have hv : Continuous fun w : {w : Slice A I I | slicePoint A I I w ∈ range f} =>
      w.val.val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  let lam : C({w : Slice A I I | slicePoint A I I w ∈ range f}, Slice A I J) :=
    ⟨fun w => ⟨⟨_, hmem w⟩, w.val.property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk ((continuous_fst.comp hv).prod_mk
        ((continuous_fst.comp (continuous_snd.comp hv)).prod_mk (hl0.comp hpc))) _) _⟩
  have hpl : ∀ w, piS A I J hIJ (lam w) = w.val := by
    intro w
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
    exact h0s ⟨_, w.property⟩
  have heq : ∀ g w, lam (epsOn A I J I g (range f) w) = epsS A I J J g (lam w) := fun _ _ => rfl
  have hzW : ∀ w ∈ zset A I I x, slicePoint A I I w ∈ range f := by
    intro w hw
    have hv' : (N ⟨w, hw⟩).v ∈ V := mem_iUnion.2 ⟨_, (N ⟨w, hw⟩).mem⟩
    exact ⟨⟨⟨_, (N ⟨w, hw⟩).zero⟩, hv'⟩, (N ⟨w, hw⟩).foot⟩
  refine ⟨range f, hWo, lam, hzW, hpl, heq, fun g n hn => ?_⟩
  -- decompose the neighbourhood into one piece for every support point
  have hj : ∀ (z : zset A I I x) (u : {w : Slice A I J | slicePoint A I J w ∈ (N z).V}),
      slicePoint A I I (piS A I J hIJ u.val) ∈ range f := by
    intro z u
    exact ⟨⟨⟨_, slice_extraZero A I J u.val⟩, mem_iUnion.2 ⟨z, u.property⟩⟩, rfl⟩
  let jm : ∀ z : zset A I I x, C({w : Slice A I J | slicePoint A I J w ∈ (N z).V},
      {w : Slice A I I | slicePoint A I I w ∈ range f}) := fun z =>
    ⟨fun u => ⟨piS A I J hIJ u.val, hj z u⟩,
      ((piS A I J hIJ).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hlj : ∀ (z : zset A I I x) (u : {w : Slice A I J | slicePoint A I J w ∈ (N z).V}),
      lam (jm z u) = u.val := by
    intro z u
    have hu : slicePoint A I J u.val ∈ V := mem_iUnion.2 ⟨z, u.property⟩
    let a : {p : GA.extraZero A.charts I J | p.val ∈ V} :=
      ⟨⟨_, slice_extraZero A I J u.val⟩, hu⟩
    have e1 : (⟨slicePoint A I I (jm z u).val, (jm z u).property⟩ : range f) = h0 a :=
      Subtype.ext rfl
    have e2 : lam0 ⟨_, (jm z u).property⟩ = slicePoint A I J u.val := by
      show (h0.symm ⟨_, (jm z u).property⟩).val.val = _
      rw [e1, h0.symm_apply_apply]
    refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
    exact e2
  have hjT : ∀ (z : zset A I I x) (u : {w : Slice A I J | slicePoint A I J w ∈ (N z).V}),
      slicePoint A I I (jm z u).val ∈ T (slicePoint A I I z.val) := fun z u =>
    hNT z _ u.property (slice_extraZero A I J u.val)
  have hrange : ∀ (z : zset A I I x) (w : {w : Slice A I I | slicePoint A I I w ∈ range f}),
      w ∈ range (jm z) ↔ slicePoint A I I w.val ∈ T (slicePoint A I I z.val) := by
    intro z w
    constructor
    · rintro ⟨u, rfl⟩
      exact hjT z u
    · intro hw
      obtain ⟨z', hz'⟩ := mem_iUnion.1 (h0.symm ⟨_, w.property⟩).property
      have h1 : slicePoint A I I w.val ∈ T (slicePoint A I I z'.val) := by
        have := hNT z' _ hz' (h0.symm ⟨_, w.property⟩).val.property
        change f (h0.symm ⟨_, w.property⟩) ∈ T (slicePoint A I I z'.val) at this
        rwa [h0s] at this
      obtain rfl := huniq z z' _ hw h1
      have hm' : slicePoint A I J (lam w) ∈ (N z).V := hz'
      exact ⟨⟨lam w, hm'⟩, Subtype.ext (hpl w)⟩
  have hrm : ∀ (z : zset A I I x) (w : range (jm z)),
      slicePoint A I J (lam w.val) ∈ (N z).V := by
    intro z w
    obtain ⟨u, hu⟩ := w.property
    rw [← hu, hlj]
    exact u.property
  let qm : ∀ z : zset A I I x, C(range (jm z),
      {w : Slice A I J | slicePoint A I J w ∈ (N z).V}) := fun z =>
    ⟨fun w => ⟨lam w.val, hrm z w⟩,
      (lam.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcov : ∀ w : {w : Slice A I I | slicePoint A I I w ∈ range f},
      ∃ z, w ∈ range (jm z) := by
    intro w
    obtain ⟨z, hz⟩ := mem_iUnion.1 (h0.symm ⟨_, w.property⟩).property
    refine ⟨z, (hrange z w).2 ?_⟩
    have := hNT z _ hz (h0.symm ⟨_, w.property⟩).val.property
    change f (h0.symm ⟨_, w.property⟩) ∈ T (slicePoint A I I z.val) at this
    rwa [h0s] at this
  have hro : ∀ z : zset A I I x, IsOpen (range (jm z)) := by
    intro z
    have e : range (jm z) = (fun w : {w : Slice A I I | slicePoint A I I w ∈ range f} =>
        slicePoint A I I w.val) ⁻¹' T (slicePoint A I I z.val) := Set.ext fun w => hrange z w
    rw [e]
    exact (hT _).2.preimage ((continuous_slicePoint A I I).comp continuous_subtype_val)
  have hdisj : ∀ (s t : zset A I I x) (w : {w : Slice A I I | slicePoint A I I w ∈ range f}),
      w ∈ range (jm s) → w ∈ range (jm t) → s = t := fun s t w hs ht =>
    huniq s t _ ((hrange s w).1 hs) ((hrange t w).1 ht)
  let P : Pieces {w : Slice A I I | slicePoint A I I w ∈ range f} (zset A I I x)
      (fun z => {w : Slice A I J | slicePoint A I J w ∈ (N z).V}) :=
    { j := jm
      q := qm
      jq := fun z w => Subtype.ext (hpl w.val)
      qj := fun z u => Subtype.ext (hlj z u)
      closed := fun z => by
        rw [← isOpen_compl_iff]
        have e : (range (jm z))ᶜ = ⋃ t ∈ ({z}ᶜ : Set (zset A I I x)), range (jm t) := by
          ext w
          simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
          constructor
          · intro h
            obtain ⟨t, ht⟩ := hcov w
            exact ⟨t, fun e => h (e ▸ ht), ht⟩
          · rintro ⟨t, ht, h⟩ h'
            exact ht (hdisj t z w h h')
        rw [e]
        exact isOpen_biUnion fun t _ => hro t
      disj := hdisj
      cover := hcov }
  refine P.acts _ (epsOn A I J I g (range f)) (mapsTo_epsOn A I J I g (range f) x)
    (fun z => epsOn A I J J g (N z).V) (fun z u hu h => hu ?_) (fun z u => rfl) n _ (fun z => ?_)
  · have h1 : epsS A I J I g (piS A I J hIJ u.val) ∈ zset A I I x := h
    exact (eps_mem_zset A I J I x g _).1 h1
  · have hz1 : (N z).v ∈ (N z).V := (N z).mem
    have hzr : slicePoint A I I z.val ∈ range f := hzW _ z.property
    let u0 : {w : Slice A I J | slicePoint A I J w ∈ (N z).V} :=
      ⟨⟨⟨_, lift_mem A I J hIJ z.val (N z).v (N z).zero ((N z).reg hz1) (N z).foot⟩,
        z.val.property⟩, hz1⟩
    have hu0 : jm z u0 = ⟨z.val, hzr⟩ := by
      refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))))
      exact (N z).foot
    have hset : P.j z ⁻¹' (Subtype.val ⁻¹' (zset A I I x)ᶜ) = {u0}ᶜ := by
      ext u
      have key : (jm z u).val ∈ zset A I I x ↔ u = u0 := by
        constructor
        · intro h
          have e : (⟨(jm z u).val, h⟩ : zset A I I x) = z :=
            huniq _ z _ (hT _).1 (hjT z u)
          have e' : jm z u = jm z u0 := by
            rw [hu0]
            have e2 : (jm z u).val = z.val := congrArg Subtype.val e
            exact Subtype.ext e2
          refine Subtype.ext ?_
          rw [← hlj z u, ← hlj z u0, e']
        · intro h
          rw [h, hu0]
          exact z.property
      exact not_congr key
    refine acts_congr_set hset (hB := ?_) ?_
    · intro u hu e
      refine hu ?_
      have e1 := congrArg (epsOn A I J J g⁻¹ (N z).V) e
      have e2 : ∀ (h : GA.Gamma A.lab (J \ I)) (w : {w : Slice A I J |
          slicePoint A I J w ∈ (N z).V}), (epsOn A I J J h (N z).V w).val.val.val.1 =
            GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) h) w.val.val.val.1 := fun _ _ => rfl
      have e3 : ∀ w : {w : Slice A I J | slicePoint A I J w ∈ (N z).V},
          epsOn A I J J g⁻¹ (N z).V (epsOn A I J J g (N z).V w) = w := by
        intro w
        refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)))
        have := rho_gext_cancel A.lab (J \ I) g⁻¹ w.val.val.val.1
        rwa [inv_inv] at this
      have e4 : epsOn A I J J g⁻¹ (N z).V u0 = u0 := by
        refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)))
        show GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g⁻¹) z.val.val.val.1 = z.val.val.val.1
        rw [show z.val.val.val.1 = 0 from z.property.1, map_zero]
      rw [e3, e4] at e1
      exact e1
    · exact acts_chart A I J hIJ m n hm hn _ (N z) u0 z.property.1 g _

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
