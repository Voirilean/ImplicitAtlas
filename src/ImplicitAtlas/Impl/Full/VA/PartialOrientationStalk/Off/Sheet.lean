import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Geom

/-! The slice `t_α = 1` of the partial deformation over the diagonal: it is a free covering of
the diagonal slice near the support, and the group acts on it through the obstruction line. -/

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

/-! ## The group actions -/

/-- The element of `Γ_J` given by `g ∈ Γ_{J∖I}`. -/
def gJ (g : GA.Gamma A.lab (J \ I)) : GA.Gamma A.lab J :=
  GA.gammaRes A.lab (Finset.subset_univ J) (gext A.lab (J \ I) g)

theorem gext_I (g : GA.Gamma A.lab (J \ I)) (a : ↥(Finset.univ : Finset ι)) (ha : a.val ∈ I) :
    gext A.lab (J \ I) g a = 1 :=
  gext_out _ _ _ _ (fun h => (Finset.mem_sdiff.1 h).2 ha)

theorem res_gJ (hIJ : I ⊆ J) (g : GA.Gamma A.lab (J \ I)) :
    GA.gammaRes A.lab hIJ (gJ A I J g) = 1 :=
  funext fun a => gext_I A I J g ⟨a.val, Finset.mem_univ _⟩ a.2

theorem gJ_mul (g h : GA.Gamma A.lab (J \ I)) :
    gJ A I J (g * h) = gJ A I J g * gJ A I J h := by
  unfold gJ
  rw [gext_mul, map_mul]

theorem gJ_one : gJ A I J 1 = 1 := by
  unfold gJ
  rw [gext_one, map_one]

theorem gJ_apply (g : GA.Gamma A.lab (J \ I)) (b : ↥J) (hb : b.val ∉ I) :
    gJ A I J g b = g ⟨b.val, Finset.mem_sdiff.2 ⟨b.2, hb⟩⟩ :=
  gext_in A.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩ (Finset.mem_sdiff.2 ⟨b.2, hb⟩)

theorem gJ_injective : Function.Injective (gJ A I J) := by
  intro g h e
  funext a
  have ha := Finset.mem_sdiff.1 a.2
  have := congrFun e ⟨a.val, ha.1⟩
  rwa [gJ_apply A I J g ⟨a.val, ha.1⟩ ha.2, gJ_apply A I J h ⟨a.val, ha.1⟩ ha.2] at this

theorem epsS_mem (K : Finset ι) (g : GA.Gamma A.lab (J \ I)) (p : ↥(VA.deform A I K)) :
    (GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g) p.val.1, p.val.2.1, p.val.2.2) ∈
      VA.deform A I K := by
  refine (VA.mem_deform A I K).2 ⟨VA.deform_subset A I K p, VA.deform_reg A I K p,
    VA.deform_nonneg A I K p, fun a ha => VA.deform_time_zero A I K p ha, fun a => ?_,
    VA.deform_posFoot A I K p⟩
  show A.charts.coord K a p.val.2.2 = p.val.2.1 a.val •
    A.lab.ρ a.val (gext A.lab (J \ I) g ⟨a.val, Finset.mem_univ _⟩)
      (p.val.1 ⟨a.val, Finset.mem_univ _⟩)
  rw [VA.deform_coord A I K p a]
  by_cases ha : a.val ∈ I
  · rw [gext_I A I J g ⟨a.val, Finset.mem_univ _⟩ ha, map_one, ContinuousLinearMap.one_apply]
  · rw [VA.deform_time_zero A I K p ha, zero_smul, zero_smul]

/-- The action on the obstruction vector alone, on the slice. -/
def epsS (K : Finset ι) (g : GA.Gamma A.lab (J \ I)) : C(Slice A I K, Slice A I K) :=
  ⟨fun w => ⟨⟨_, epsS_mem A I J K g w.val⟩, w.property⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      (((GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g)).continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prod_mk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))) _) _⟩

theorem tauS_mem (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    (w.val.val.1, w.val.val.2.1, A.charts.act J (gJ A I J g) w.val.val.2.2) ∈
      VA.deform A I J := by
  have h : (GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g)
        (GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g⁻¹) w.val.val.1), w.val.val.2.1,
      A.charts.act J (gJ A I J g) w.val.val.2.2) ∈ VA.deform A I J :=
    VA.deformAct_mem A I J (gext A.lab (J \ I) g) ⟨_, epsS_mem A I J J g⁻¹ w.val⟩
  rwa [rho_gext_cancel] at h

/-- The action on the chart point alone, on the slice. -/
def tauS (g : GA.Gamma A.lab (J \ I)) : C(Slice A I J, Slice A I J) :=
  ⟨fun w => ⟨⟨_, tauS_mem A I J g w⟩, w.property⟩,
    Continuous.subtype_mk (Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prod_mk
        ((continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))).prod_mk
          ((A.charts.act_continuous J _).comp (continuous_slicePoint A I J)))) _) _⟩

theorem tauS_mul (g h : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    tauS A I J g (tauS A I J h w) = tauS A I J (g * h) w := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
  show A.charts.act J (gJ A I J g) (A.charts.act J (gJ A I J h) w.val.val.2.2) =
    A.charts.act J (gJ A I J (g * h)) w.val.val.2.2
  rw [gJ_mul, A.charts.act_mul]

theorem tauS_one (w : Slice A I J) : tauS A I J 1 w = w := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
  show A.charts.act J (gJ A I J 1) w.val.val.2.2 = w.val.val.2.2
  rw [gJ_one, A.charts.act_one]

theorem deformAct_slice (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    VA.deformAct A I J (gext A.lab (J \ I) g) w.val = (tauS A I J g (epsS A I J J g w)).val :=
  rfl

/-- The projection of the slice to the diagonal slice. -/
def piS (hIJ : I ⊆ J) : C(Slice A I J, Slice A I I) :=
  ⟨fun w => ⟨VA.deformMap A I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ w.val,
      w.property⟩,
    ((VA.deformMap A I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).continuous.comp
      continuous_subtype_val).subtype_mk _⟩

theorem piS_point (hIJ : I ⊆ J) (w : Slice A I J) :
    slicePoint A I I (piS A I J hIJ w) =
      (A.transitions.psi I J hIJ ⟨slicePoint A I J w, slice_extraZero A I J w⟩).val := rfl

theorem piS_tau (hIJ : I ⊆ J) (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    piS A I J hIJ (tauS A I J g w) = piS A I J hIJ w := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_)))
  show (A.transitions.psi I J hIJ ⟨A.charts.act J (gJ A I J g) (slicePoint A I J w), _⟩).val =
    (A.transitions.psi I J hIJ ⟨slicePoint A I J w, slice_extraZero A I J w⟩).val
  rw [A.transitions.equivariant I J hIJ (gJ A I J g) ⟨_, slice_extraZero A I J w⟩]
  show A.charts.act I (GA.gammaRes A.lab hIJ (gJ A I J g)) _ = _
  rw [res_gJ A I J hIJ, A.charts.act_one]

theorem piS_eps (hIJ : I ⊆ J) (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    piS A I J hIJ (epsS A I J J g w) = epsS A I J I g (piS A I J hIJ w) := rfl

/-- The fibres of the projection are the orbits of `Γ_{J∖I}`. -/
theorem piS_fibre (hIJ : I ⊆ J) (u v : Slice A I J) (h : piS A I J hIJ u = piS A I J hIJ v) :
    ∃ g, tauS A I J g u = v := by
  have h1 : u.val.val.1 = v.val.val.1 := congrArg (fun w : Slice A I I => w.val.val.1) h
  have h2 : u.val.val.2.1 = v.val.val.2.1 := congrArg (fun w : Slice A I I => w.val.val.2.1) h
  have h3 := congrArg (slicePoint A I I) h
  rw [piS_point, piS_point] at h3
  obtain ⟨k, hk, hact⟩ := (A.transitions.orbit I J hIJ ⟨_, slice_extraZero A I J u⟩
    ⟨_, slice_extraZero A I J v⟩).1 (Subtype.ext h3)
  let g : GA.Gamma A.lab (J \ I) := fun a => k ⟨a.val, (Finset.mem_sdiff.1 a.2).1⟩
  have hg : gJ A I J g = k := by
    funext b
    by_cases hb : b.val ∈ I
    · have e1 : gJ A I J g b = 1 := gext_I A I J g ⟨b.val, Finset.mem_univ _⟩ hb
      have e2 : k b = 1 := congrFun hk ⟨b.val, hb⟩
      rw [e1, e2]
    · rw [gJ_apply A I J g b hb]
  refine ⟨g, Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 ?_)))⟩
  show A.charts.act J (gJ A I J g) u.val.val.2.2 = v.val.val.2.2
  rw [hg]
  exact hact

/-- The action on the slice is free over the regular locus. -/
theorem tauS_free (hIJ : I ⊆ J) (g g' : GA.Gamma A.lab (J \ I)) (u : Slice A I J)
    (h : tauS A I J g u = tauS A I J g' u) : g = g' := by
  obtain ⟨y, hy, hf⟩ := slice_foot A I J u
  obtain ⟨_, _, hfree⟩ := A.lifts I J hIJ _ y hf hy
  have h3 : A.charts.act J (gJ A I J g) (slicePoint A I J u) =
      A.charts.act J (gJ A I J g') (slicePoint A I J u) := congrArg (slicePoint A I J) h
  have h4 : A.charts.act J (gJ A I J (g'⁻¹ * g)) (slicePoint A I J u) = slicePoint A I J u := by
    rw [gJ_mul, A.charts.act_mul, h3, ← A.charts.act_mul, ← gJ_mul, inv_mul_cancel, gJ_one,
      A.charts.act_one]
  have h5 := hfree (gJ A I J (g'⁻¹ * g)) (res_gJ A I J hIJ _) h4
  have h6 : g'⁻¹ * g = 1 := gJ_injective A I J (h5.trans (gJ_one A I J).symm)
  exact (inv_mul_eq_one.1 h6).symm

/-! ## The supports -/

/-- The support of a point of `X` on the slice. -/
def zset (K : Finset ι) (x : X) : Set (Slice A I K) :=
  Subtype.val ⁻¹' VA.supp A I K ⟨{x}, isCompact_singleton⟩

theorem piS_mem_zset (hIJ : I ⊆ J) (x : X) (w : Slice A I J) :
    piS A I J hIJ w ∈ zset A I I x ↔ w ∈ zset A I J x :=
  VA.deformMap_mem_supp_iff A I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ _ w.val

theorem tauS_eps_mem_zset (x : X) (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    tauS A I J g (epsS A I J J g w) ∈ zset A I J x ↔ w ∈ zset A I J x :=
  VA.deformAct_mem_supp_iff A I J (gext A.lab (J \ I) g) _ w.val

theorem eps_mem_zset (K : Finset ι) (x : X) (g : GA.Gamma A.lab (J \ I)) (w : Slice A I K) :
    epsS A I J K g w ∈ zset A I K x ↔ w ∈ zset A I K x := by
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
  · have := congrArg (GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g⁻¹)) h
    have h2 := rho_gext_cancel A.lab (J \ I) g⁻¹ w.val.val.1
    rw [inv_inv] at h2
    rw [map_zero] at this
    exact h2.symm.trans this
  · show GA.rhoI A.lab Finset.univ (gext A.lab (J \ I) g) w.val.val.1 = 0
    rw [show w.val.val.1 = 0 from h, map_zero]

theorem eps_eps (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    epsS A I J J g (epsS A I J J g⁻¹ w) = w := by
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  exact rho_gext_cancel A.lab (J \ I) g _

theorem tau_mem_zset (x : X) (g : GA.Gamma A.lab (J \ I)) (w : Slice A I J) :
    tauS A I J g w ∈ zset A I J x ↔ w ∈ zset A I J x := by
  have h := (tauS_eps_mem_zset A I J x g (epsS A I J J g⁻¹ w)).trans
    (eps_mem_zset A I J J x g⁻¹ w)
  rwa [eps_eps] at h

/-! ## Local sheets -/

/-- The point of the slice over `w` with chart point `v`. -/
theorem lift_mem (hIJ : I ⊆ J) (w : Slice A I I) (v : A.charts.space J)
    (hv : v ∈ GA.extraZero A.charts I J) (hr : v ∈ A.charts.reg J)
    (hp : (A.transitions.psi I J hIJ ⟨v, hv⟩).val = slicePoint A I I w) :
    (w.val.val.1, w.val.val.2.1, v) ∈ VA.deform A I J := by
  have hf : GA.Foot A.transitions I J v (slicePoint A I I w) := ⟨hIJ, hv, hp⟩
  refine (VA.mem_deform A I J).2 ⟨hIJ, hr, VA.deform_nonneg A I I w.val,
    fun a ha => VA.deform_time_zero A I I w.val ha, fun a => ?_, ?_⟩
  · show A.charts.coord J a v =
      w.val.val.2.1 a.val • w.val.val.1 ⟨a.val, Finset.mem_univ _⟩
    by_cases ha : a.val ∈ I
    · have h1 := A.compatible.2.2.1 I J hIJ v _ hf ⟨a.val, ha⟩
      have h2 := VA.deform_coord A I I w.val ⟨a.val, ha⟩
      exact h1.symm.trans h2
    · rw [VA.deform_time_zero A I I w.val ha, zero_smul]
      exact hv a ha
  · show ∃ y ∈ A.charts.reg (VA.positiveIndex w.val.val.2.1),
      GA.Foot A.transitions (VA.positiveIndex w.val.val.2.1) J v y
    have e : VA.positiveIndex w.val.val.2.1 = I := by
      rw [slice_time A I I w, positiveIndex_timeOne]
    rw [e]
    exact ⟨_, VA.deform_reg A I I w.val, hf⟩

theorem exists_lift (hIJ : I ⊆ J) (x : X) (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary)
    (z : Slice A I I) (hz : z ∈ zset A I I x) :
    ∃ (v : A.charts.space J) (hv : v ∈ GA.extraZero A.charts I J),
      (A.transitions.psi I J hIJ ⟨v, hv⟩).val = slicePoint A I I z ∧ v ∈ A.charts.reg J ∧
        v ∉ A.charts.bd J := by
  obtain ⟨y1, hy1, hf1⟩ := hxJ
  obtain ⟨y', hf2, hf3⟩ :=
    (A.compatible.2.1 ∅ I J (Finset.empty_subset I) hIJ y1 (A.base x)).1 hf1
  obtain ⟨x0, hx0, hf4⟩ := hz.2
  rw [Set.mem_singleton_iff.1 hx0] at hf4
  obtain ⟨h5, e5, p5⟩ := hf3
  obtain ⟨h6, e6, p6⟩ := hf4
  obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h5 ⟨y', e5⟩ ⟨_, e6⟩).1
    (Subtype.ext (p5.trans p6.symm))
  let g' : GA.Gamma A.lab J := GA.gammaExtend A.lab hIJ g
  have hres : GA.gammaRes A.lab hIJ g' = g := by
    funext a
    show GA.gammaExtend A.lab hIJ g ⟨a.val, hIJ a.2⟩ = g a
    unfold GA.gammaExtend
    rw [dif_pos a.2]
  have hf5 := GA.Foot.act (P := A.transitions) hIJ hf2 g'
  have e7 : A.charts.resAct hIJ g' y' = slicePoint A I I z := by
    show A.charts.act I (GA.gammaRes A.lab hIJ g') y' = _
    rw [hres]
    exact hg
  rw [e7] at hf5
  obtain ⟨_, hv, hp⟩ := hf5
  refine ⟨_, hv, hp, A.charts.reg_act J g' y1 hy1, fun h => hb ?_⟩
  rw [A.charts.act_mem_bd_iff J g' y1] at h
  exact (A.compatible.2.2.2.2.2.2 ∅ J y1 (A.base x) hf1).1 h

/-- A neighbourhood of a lifted point on which the footprint map is injective and which carries a
product chart. -/
structure Nbhd (hIJ : I ⊆ J) (m : ℕ) (y0 : A.charts.space I) where
  V : Set (A.charts.space J)
  isOpen : IsOpen V
  e : PartialHomeomorph (A.charts.space J) (VFC.Rn m × GA.E A.lab (J \ I))
  sub : V ⊆ e.source
  added : ∀ z ∈ e.source, (e z).2 = GA.added A.charts I J z
  v : A.charts.space J
  mem : v ∈ V
  zero : v ∈ GA.extraZero A.charts I J
  foot : (A.transitions.psi I J hIJ ⟨v, zero⟩).val = y0
  reg : V ⊆ A.charts.reg J
  regfoot : ∀ z ∈ V, ∀ (hz : z ∈ GA.extraZero A.charts I J),
    (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I
  free : ∀ g : GA.Gamma A.lab J, GA.gammaRes A.lab hIJ g = 1 → ∀ z ∈ V,
    A.charts.act J g z ∈ V → g = 1

theorem exists_nbhd (hIJ : I ⊆ J) (x : X) (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary)
    (m : ℕ) (hm : (m : ℤ) = d + (GA.dimE A.lab I : ℤ)) (z : Slice A I I)
    (hz : z ∈ zset A I I x) : Nonempty (Nbhd A I J hIJ m (slicePoint A I I z)) := by
  obtain ⟨v, hv, hp, hr, hnb⟩ := exists_lift A I J hIJ x hxJ hb z hz
  let zl : Slice A I J := ⟨⟨_, lift_mem A I J hIJ z v hv hr hp⟩, z.property⟩
  obtain ⟨_, hproj, U, hUo, hvU, hUr, hUf⟩ := exists_shrunk A I J hIJ zl
  change GA.LocalProjection A.charts d I J v at hproj
  change v ∈ U at hvU
  have hy0 : slicePoint A I I z ∈ A.charts.reg I := VA.deform_reg A I I z.val
  obtain ⟨_, _, hfree⟩ := A.lifts I J hIJ v _ ⟨hIJ, hv, hp⟩ hy0
  have hsep : ∀ g : GA.Gamma A.lab J, ∃ S : Set (A.charts.space J), IsOpen S ∧ v ∈ S ∧
      (GA.gammaRes A.lab hIJ g = 1 → ∀ y ∈ S, A.charts.act J g y ∈ S → g = 1) := by
    intro g
    by_cases hg : GA.gammaRes A.lab hIJ g = 1 ∧ g ≠ 1
    · have hne : v ≠ A.charts.act J g v := fun h => hg.2 (hfree g hg.1 h.symm)
      have := A.charts.hausdorff J
      obtain ⟨P, Q, hP, hQ, hvP, hvQ, hd⟩ := t2_separation hne
      refine ⟨P ∩ A.charts.act J g ⁻¹' Q, hP.inter (hQ.preimage (A.charts.act_continuous J g)),
        ⟨hvP, hvQ⟩, fun _ y hy hgy => ?_⟩
      exact absurd (hd.le_bot (⟨hgy.1, hy.2⟩ : A.charts.act J g y ∈ P ∩ Q)) (fun h => h)
    · refine ⟨univ, isOpen_univ, mem_univ _, fun h y _ _ => ?_⟩
      by_contra hne
      exact hg ⟨h, hne⟩
  choose S hSo hvS hS using hsep
  have hm' : ∃ e : PartialHomeomorph (A.charts.space J) (VFC.Rn m × GA.E A.lab (J \ I)),
      v ∈ e.source ∧ ∀ y ∈ e.source, (e y).2 = GA.added A.charts I J y := by
    rcases hproj with ⟨k, hk, e, hve, he⟩ | ⟨k, _, e, _, hvb, _⟩
    · have hkm : k = m := by omega
      subst hkm
      exact ⟨e, hve, fun y hy => (he y hy).1⟩
    · exact absurd hvb hnb
  obtain ⟨e, hve, he⟩ := hm'
  refine ⟨{
    V := (⋂ g, S g) ∩ U ∩ e.source
    isOpen := ((isOpen_iInter_of_finite hSo).inter hUo).inter e.open_source
    e := e
    sub := inter_subset_right
    added := he
    v := v
    mem := ⟨⟨mem_iInter.2 hvS, hvU⟩, hve⟩
    zero := hv
    foot := hp
    reg := fun y hy => hUr hy.1.2
    regfoot := fun y hy hy' => hUf y hy.1.2 hy'
    free := fun g hg y hy hgy => hS g hg y (mem_iInter.1 hy.1.1 g) (mem_iInter.1 hgy.1.1 g) }⟩

theorem zset_point_injective (x : X) (z z' : Slice A I I) (hz : z ∈ zset A I I x)
    (hz' : z' ∈ zset A I I x) (h : slicePoint A I I z = slicePoint A I I z') : z = z' := by
  refine Subtype.ext (Subtype.ext (Prod.ext (hz.1.trans hz'.1.symm) (Prod.ext ?_ h)))
  rw [slice_time A I I z, slice_time A I I z']

/-- The action of `g` on an `ε`-invariant subset given by a condition on chart points. -/
def epsOn (K : Finset ι) (g : GA.Gamma A.lab (J \ I)) (W : Set (A.charts.space K)) :
    C({w : Slice A I K | slicePoint A I K w ∈ W}, {w : Slice A I K | slicePoint A I K w ∈ W}) :=
  ⟨fun w => ⟨epsS A I J K g w.val, w.property⟩,
    ((epsS A I J K g).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapsTo_epsOn (K : Finset ι) (g : GA.Gamma A.lab (J \ I)) (W : Set (A.charts.space K))
    (x : X) : MapsTo (epsOn A I J K g W) (Subtype.val ⁻¹' (zset A I K x)ᶜ)
      (Subtype.val ⁻¹' (zset A I K x)ᶜ) :=
  fun w hw h => hw ((eps_mem_zset A I J K x g w.val).1 h)

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
