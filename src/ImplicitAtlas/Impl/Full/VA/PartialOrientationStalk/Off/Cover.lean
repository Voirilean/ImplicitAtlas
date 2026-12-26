import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Sheet

/-! The slice over the diagonal support is a trivial covering of the diagonal slice with a
continuous sheet, on which `Γ_{J∖I}` acts through the obstruction line. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

theorem acts_congr_set {Y : Type} [TopologicalSpace Y] {A B : Set Y} (e : A = B) {f : C(Y, Y)}
    {hA : MapsTo f A A} {hB : MapsTo f B B} {n : ℕ} {c : R} (h : Acts R B f hB n c) :
    Acts R A f hA n c := by
  subst e
  exact h

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-- The coordinates complementary to `I`, split along `J`. -/
def splitM (hIJ : I ⊆ J) (m : ℕ) (a0 : VFC.Rn m) :
    ((VFC.Rn m × GA.E A.lab (Finset.univ \ J)) × GA.E A.lab (J \ I)) ≃ₜ
      (VFC.Rn m × GA.E A.lab (Finset.univ \ I)) where
  toFun p := (p.1.1 + a0, fun b =>
    if h : b.val ∈ J then p.2 ⟨b.val, Finset.mem_sdiff.2 ⟨h, (Finset.mem_sdiff.1 b.2).2⟩⟩
    else p.1.2 ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩)
  invFun q := ((q.1 - a0, fun b => q.2 ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _,
      fun h => (Finset.mem_sdiff.1 b.2).2 (hIJ h)⟩⟩),
    fun b => q.2 ⟨b.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 b.2).2⟩⟩)
  left_inv p := by
    refine Prod.ext (Prod.ext (add_sub_cancel_right _ _) (funext fun b => ?_))
      (funext fun b => ?_)
    · show dite _ _ _ = p.1.2 b
      rw [dif_neg (Finset.mem_sdiff.1 b.2).2]
    · show dite _ _ _ = p.2 b
      rw [dif_pos (Finset.mem_sdiff.1 b.2).1]
  right_inv q := by
    refine Prod.ext (sub_add_cancel _ _) (funext fun b => ?_)
    by_cases h : b.val ∈ J
    · simp only [dif_pos h]
    · simp only [dif_neg h]
  continuous_toFun := by
    refine Continuous.prod_mk ((continuous_fst.comp continuous_fst).add continuous_const)
      (continuous_pi fun b => ?_)
    by_cases h : b.val ∈ J
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_snd
    · simp only [dif_neg h]
      exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
  continuous_invFun := by
    refine Continuous.prod_mk (Continuous.prod_mk (continuous_fst.sub continuous_const)
      (continuous_pi fun b => ?_)) (continuous_pi fun b => ?_)
    · exact (continuous_apply _).comp continuous_snd
    · exact (continuous_apply _).comp continuous_snd

/-- An action computed in an open chart is computed by the action on the model. -/
theorem acts_chartlike {Z M : Type} [TopologicalSpace Z] [TopologicalSpace M] [T1Space M]
    (U : Set M) (hU : IsOpen U) (h : Z ≃ₜ U) (f : C(Z, Z)) (fM : C(M, M)) (u0 : Z) (q0 : M)
    (hq0 : (h u0).val = q0) (hfM : MapsTo fM {q0}ᶜ {q0}ᶜ) (hf : MapsTo f {u0}ᶜ {u0}ᶜ)
    (hc : ∀ z, (h (f z)).val = fM (h z).val) (n : ℕ) (c : R)
    (hM : Acts R {q0}ᶜ fM hfM n c) : Acts R {u0}ᶜ f hf n c := by
  have hfU : ∀ q : U, fM q.val ∈ U := by
    intro q
    have := (h (f (h.symm q))).property
    rwa [hc, h.apply_symm_apply] at this
  let fU : C(U, U) := ⟨fun q => ⟨fM q.val, hfU q⟩,
    (fM.continuous.comp continuous_subtype_val).subtype_mk hfU⟩
  have hfU' : MapsTo fU (Subtype.val ⁻¹' ({q0}ᶜ : Set M)) (Subtype.val ⁻¹' ({q0}ᶜ : Set M)) :=
    fun q hq => hfM hq
  have hq0U : ({q0} : Set M) ⊆ U := by
    rintro q rfl
    rw [← hq0]
    exact (h u0).property
  have hexc : MapsTo (incl U) (Subtype.val ⁻¹' ({q0}ᶜ : Set M)) {q0}ᶜ := fun _ h => h
  have hA : Acts R (Subtype.val ⁻¹' ({q0}ᶜ : Set M)) fU hfU' n c :=
    acts_pull _ _ fU fM (incl U) hfU' hfM hexc (fun _ => rfl) n c
      (closedExcision R U {q0} hU isClosed_singleton hq0U n hexc).1 hM
  have hmem : ∀ q : U, h.symm q ∈ ({u0}ᶜ : Set Z) ↔ q ∈ Subtype.val ⁻¹' ({q0}ᶜ : Set M) := by
    intro q
    refine not_congr ?_
    show h.symm q = u0 ↔ q.val = q0
    constructor
    · intro e
      rw [← hq0, ← e, h.apply_symm_apply]
    · intro e
      have e' : q = h u0 := Subtype.ext (e.trans hq0.symm)
      rw [e', h.symm_apply_apply]
  have hcomm : ∀ q : U, h.symm (fU q) = f (h.symm q) := by
    intro q
    refine h.injective (Subtype.ext ?_)
    rw [h.apply_symm_apply, hc, h.apply_symm_apply]
    rfl
  exact acts_homeo _ _ fU f h.symm hfU' hf hmem hcomm n c hA

/-- The action of `Γ_{J∖I}` on the local homology of the model at the support point. -/
theorem acts_model (hIJ : I ⊆ J) (m n : ℕ) (hm : (m : ℤ) = d + (GA.dimE A.lab I : ℤ))
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (g : GA.Gamma A.lab (J \ I))
    (ρ : C(GA.E A.lab (Finset.univ \ I), GA.E A.lab (Finset.univ \ I)))
    (hρ : ∀ (e : GA.E A.lab (Finset.univ \ I)) (b : ↥(Finset.univ \ I)),
      ρ e b = A.lab.ρ b.val (gext A.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩) (e b))
    (a0 : VFC.Rn m)
    (hfM : MapsTo (idProd (VFC.Rn m) ρ) {((a0, 0) : VFC.Rn m × GA.E A.lab (Finset.univ \ I))}ᶜ
      {((a0, 0) : VFC.Rn m × GA.E A.lab (Finset.univ \ I))}ᶜ) :
    Acts R {((a0, 0) : VFC.Rn m × GA.E A.lab (Finset.univ \ I))}ᶜ (idProd (VFC.Rn m) ρ) hfM n
      (obsC R A.lab (J \ I) g) := by
  have hbase := obsAct_eq (R := R) A.lab (J \ I) g
  have hrank : Module.finrank ℝ (VFC.Rn m × GA.E A.lab (Finset.univ \ J)) =
      m + GA.dimE A.lab (Finset.univ \ J) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_E]
  have hdeg : GA.dimE A.lab (J \ I) + (m + GA.dimE A.lab (Finset.univ \ J)) = n := by
    have e1 : GA.dimE A.lab (J \ I) + GA.dimE A.lab I = GA.dimE A.lab J :=
      Finset.sum_sdiff hIJ
    have e2 : GA.dimE A.lab (Finset.univ \ J) + GA.dimE A.lab J =
        GA.dimE A.lab Finset.univ := Finset.sum_sdiff (Finset.subset_univ J)
    omega
  have hvec : Acts R (slot (VFC.Rn m × GA.E A.lab (Finset.univ \ J))
        ({0} : Set (GA.E A.lab (J \ I))))
      (idProd (VFC.Rn m × GA.E A.lab (Finset.univ \ J)) (GA.rhoMap A.lab (J \ I) g))
      (mapsTo_idProd (GA.rhoMap_mapsTo A.lab (J \ I) g)) n (obsC R A.lab (J \ I) g) := by
    rw [← hdeg]
    exact acts_vec ({0} : Set (GA.E A.lab (J \ I))) isClosed_singleton
      (GA.rhoMap A.lab (J \ I) g) (GA.rhoMap_mapsTo A.lab (J \ I) g) _ _ hbase _ hrank
  let T := splitM A I J hIJ m a0
  have hT0 : T 0 = (a0, 0) := by
    refine Prod.ext (zero_add _) ?_
    funext b
    show dite _ _ _ = (0 : GA.E A.lab (Finset.univ \ I)) b
    by_cases hb : b.val ∈ J
    · rw [dif_pos hb]
      rfl
    · rw [dif_neg hb]
      rfl
  have hTmem : ∀ p, T p ∈ ({((a0, 0) : VFC.Rn m × GA.E A.lab (Finset.univ \ I))}ᶜ : Set _) ↔
      p ∈ slot (VFC.Rn m × GA.E A.lab (Finset.univ \ J)) ({0} : Set (GA.E A.lab (J \ I))) := by
    intro p
    have e : T p = (a0, 0) ↔ p = 0 := by
      constructor
      · intro hp
        exact T.injective (hp.trans hT0.symm)
      · intro hp
        rw [hp, hT0]
    rw [mem_slot, mem_compl_iff, mem_singleton_iff, e, mem_singleton_iff]
    constructor
    · intro hp h1 h2
      exact hp (Prod.ext h1 h2)
    · intro hp h
      exact hp (by rw [h]; rfl) (by rw [h]; rfl)
  have hTc : ∀ p, T (idProd (VFC.Rn m × GA.E A.lab (Finset.univ \ J))
      (GA.rhoMap A.lab (J \ I) g) p) = idProd (VFC.Rn m) ρ (T p) := by
    intro p
    refine Prod.ext rfl (funext fun b => ?_)
    show _ = ρ (T p).2 b
    rw [hρ]
    show dite _ _ _ = A.lab.ρ b.val (gext A.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩) (dite _ _ _)
    by_cases hb : b.val ∈ J
    · have hb' : b.val ∈ J \ I := Finset.mem_sdiff.2 ⟨hb, (Finset.mem_sdiff.1 b.2).2⟩
      rw [dif_pos hb, dif_pos hb, gext_in A.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩ hb']
      rfl
    · have hb' : b.val ∉ J \ I := fun c => hb (Finset.mem_sdiff.1 c).1
      rw [dif_neg hb, dif_neg hb, gext_out A.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩ hb', map_one,
        ContinuousLinearMap.one_apply]
      rfl
  exact acts_homeo _ _ _ (idProd (VFC.Rn m) ρ) T _ hfM hTmem hTc n _ hvec

/-- A neighbourhood of a lifted point on which the footprint map is injective and which carries a
product chart. -/
theorem acts_chart (hIJ : I ⊆ J) (m n : ℕ) (hm : (m : ℤ) = d + (GA.dimE A.lab I : ℤ))
    (hn : (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ)) (y0 : A.charts.space I)
    (N : Nbhd A I J hIJ m y0) (u0 : {w : Slice A I J | slicePoint A I J w ∈ N.V})
    (hu1 : u0.val.val.val.1 = 0) (g : GA.Gamma A.lab (J \ I))
    (hmt : MapsTo (epsOn A I J J g N.V) {u0}ᶜ {u0}ᶜ) :
    Acts R {u0}ᶜ (epsOn A I J J g N.V) hmt n (obsC R A.lab (J \ I) g) := by
  obtain ⟨e', he'⟩ : ∃ e', e' = N.e.restr N.V := ⟨_, rfl⟩
  have hsrc : e'.source = N.V := by
    rw [he', N.e.restr_source' N.V N.isOpen]
    exact inter_eq_self_of_subset_right N.sub
  have h1 : ∀ z ∈ e'.source, z ∈ A.charts.reg J := fun z hz => N.reg (hsrc ▸ hz)
  have h2 : ∀ z ∈ e'.source, ∀ (hz : z ∈ GA.extraZero A.charts I J),
      (A.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A.charts.reg I :=
    fun z hz => N.regfoot z (hsrc ▸ hz)
  have h3 : ∀ z ∈ e'.source, (e' z).2 = GA.added A.charts I J z := by
    intro z hz
    rw [he']
    exact N.added z (N.sub (hsrc ▸ hz))
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = sliceChart A I J hIJ e' h1 h2 h3 u0.val := ⟨_, rfl⟩
  have hsource : φ.source = {w : Slice A I J | slicePoint A I J w ∈ N.V} := by
    rw [hφ]
    show slicePoint A I J ⁻¹' e'.source = _
    rw [hsrc]
    rfl
  obtain ⟨h, hval⟩ : ∃ h : {w : Slice A I J | slicePoint A I J w ∈ N.V} ≃ₜ φ.target,
      ∀ w, (h w).val = φ w.val :=
    ⟨(Homeomorph.setCongr hsource.symm).trans φ.toHomeomorphSourceTarget, fun _ => rfl⟩
  have hφv : ∀ w, φ w = ((e' (slicePoint A I J w)).1, freeVec A I J w) := by
    intro w
    rw [hφ]
    rfl
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : C(GA.E A.lab (Finset.univ \ I), GA.E A.lab (Finset.univ \ I)),
      ρ = GA.rhoMap A.lab (Finset.univ \ I)
        (GA.gammaRes A.lab (Finset.subset_univ (Finset.univ \ I)) (gext A.lab (J \ I) g)) :=
    ⟨_, rfl⟩
  have hρ : ∀ (e : GA.E A.lab (Finset.univ \ I)) (b : ↥(Finset.univ \ I)),
      ρ e b = A.lab.ρ b.val (gext A.lab (J \ I) g ⟨b.val, Finset.mem_univ _⟩) (e b) := by
    intro e b
    rw [hρdef]
    rfl
  have hcomm : ∀ w, φ (epsS A I J J g w) = idProd (VFC.Rn m) ρ (φ w) := by
    intro w
    rw [hφv, hφv]
    refine Prod.ext rfl (funext fun b => ?_)
    show _ = ρ (freeVec A I J w) b
    rw [hρ]
    rfl
  have hq02 : freeVec A I J u0.val = 0 := by
    funext a
    exact congrFun hu1 ⟨a.val, Finset.mem_univ _⟩
  have hq0 : (h u0).val = ((e' (slicePoint A I J u0.val)).1, 0) := by
    rw [hval, hφv, hq02]
  have hρ0 : ρ 0 = 0 := by
    rw [hρdef]
    exact map_zero (GA.rhoI A.lab _ _)
  have hρinj : Function.Injective ρ := by
    rw [hρdef]
    exact GA.rhoMap_injective _ _ _
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 = (e' (slicePoint A I J u0.val)).1 := ⟨_, rfl⟩
  rw [← ha0] at hq0
  have hfM : MapsTo (idProd (VFC.Rn m) ρ)
      {((a0, 0) : VFC.Rn m × GA.E A.lab (Finset.univ \ I))}ᶜ
      {((a0, 0) : VFC.Rn m × GA.E A.lab (Finset.univ \ I))}ᶜ := by
    intro q hq e
    refine hq ?_
    have e' : idProd (VFC.Rn m) ρ q = (a0, 0) := e
    have e1 : q.1 = a0 := by
      have := congrArg Prod.fst e'
      exact this
    have e2 : ρ q.2 = 0 := by
      have := congrArg Prod.snd e'
      exact this
    exact Prod.ext e1 (hρinj (e2.trans hρ0.symm))
  have hM := acts_model (R := R) A I J hIJ m n hm hn g ρ hρ a0 hfM
  refine acts_chartlike φ.target φ.open_target h (epsOn A I J J g N.V) (idProd (VFC.Rn m) ρ)
    u0 (a0, 0) hq0 hfM hmt (fun w => ?_) n _ hM
  rw [hval, hval]
  exact hcomm w.val

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
