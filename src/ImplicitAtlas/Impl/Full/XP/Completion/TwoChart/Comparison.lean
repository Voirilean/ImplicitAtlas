import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof

/-!
# Comparison of a pure K-presheaf with the Cech cohomology of its degree zero part

The statement is Proposition A.5.4 for rational coefficients, obtained from
`cech_purity_proved`.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.XP ImplicitAtlas.Full.HA
open scoped Classical DirectSum
noncomputable section
set_option maxHeartbeats 1000000
namespace ImplicitAtlas.Impl.Full.XP.Completion.TwoChart.Cmp

variable {X : Type} [TopologicalSpace X]

def toHA (F : KPresheaf X) : KComplex ℚ X where
  obj := F.obj
  res := F.res
  res_id := F.res_id
  res_comp := F.res_comp

/-- Vanishing in degree `i` as vanishing of the homology module. -/
theorem subsingleton_of_vanishes (F : KPresheaf X) (K : KSet X) (i : ℤ) (h : F.vanishes K i) :
    Subsingleton ↥((F.obj K).homology i) := by
  have hexact : (F.obj K).ExactAt i := by
    rw [(F.obj K).exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro z hz
    exact h z hz
  have hz := hexact.isZero_homology
  refine ⟨fun a b => ?_⟩
  have e := hz.eq_of_src (𝟙 _) 0
  have ha := congrArg (fun f => f a) e
  have hb := congrArg (fun f => f b) e
  exact ha.trans hb.symm

theorem exists_cycle (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i : ℤ) (z : C.X i)
    (hz : C.d i (i + 1) z = 0) : ∃ c : C.cycles i, C.iCycles i c = z := by
  have hz' : (C.sc i).g z = 0 := by
    have e : (ComplexShape.up ℤ).next i = i + 1 := by simp
    show C.d i ((ComplexShape.up ℤ).next i) z = 0
    rw [e]
    exact hz
  refine ⟨(C.sc i).moduleCatCyclesIso.inv ⟨z, hz'⟩, ?_⟩
  exact congrArg (fun f => f ⟨z, hz'⟩) (C.sc i).moduleCatCyclesIso_inv_iCycles

theorem d_iCycles_apply (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i j : ℤ) (c : C.cycles i) :
    C.d i j (C.iCycles i c) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  rfl

theorem homologyπ_eq_zero_iff (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i : ℤ)
    (c : C.cycles i) :
    C.homologyπ i c = 0 ↔ ∃ y : C.X (i - 1), C.d (i - 1) i y = C.iCycles i c := by
  have hprev : (ComplexShape.up ℤ).prev i = i - 1 := by simp
  have hex : (ShortComplex.mk (C.toCycles (i - 1) i) (C.homologyπ i)
      (C.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (i - 1) i hprev)
  have key : ∀ y : C.X (i - 1), C.iCycles i (C.toCycles (i - 1) i y) = C.d (i - 1) i y := by
    intro y
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c h
    exact ⟨y, (key y).symm.trans (congrArg _ hy)⟩
  · rintro ⟨y, hy⟩
    have hc : C.toCycles (i - 1) i y = c :=
      (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance ((key y).trans hy)
    rw [← hc, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    rfl

theorem homologyπ_surjective (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) (i : ℤ) :
    Function.Surjective (C.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem map_homologyπ {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : C ⟶ D) (i : ℤ)
    (c : C.cycles i) :
    HomologicalComplex.homologyMap f i (C.homologyπ i c) =
      D.homologyπ i (HomologicalComplex.cyclesMap f i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]
  rfl

theorem iCycles_map {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : C ⟶ D) (i : ℤ)
    (c : C.cycles i) :
    D.iCycles i (HomologicalComplex.cyclesMap f i c) = f.f i (C.iCycles i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
  rfl

theorem compactContinuity_of (F : KPresheaf X) (h : F.continuousOnCompacts) :
    compactContinuity (toHA F) := by
  intro K i
  constructor
  · intro a
    obtain ⟨c, rfl⟩ := homologyπ_surjective (F.obj K) i a
    obtain ⟨L, hint, hKL, a', y, ha', hy⟩ :=
      (h K i).1 ((F.obj K).iCycles i c) (d_iCycles_apply _ _ _ _)
    obtain ⟨c', hc'⟩ := exists_cycle (F.obj L) i a' ha'
    refine ⟨L, hint, hKL, (F.obj L).homologyπ i c', ?_⟩
    show HomologicalComplex.homologyMap (F.res L K hKL) i ((F.obj L).homologyπ i c') =
      (F.obj K).homologyπ i c
    rw [map_homologyπ, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff]
    refine ⟨y, ?_⟩
    rw [map_sub, iCycles_map, hc']
    exact hy.symm
  · intro L hint hKL b hb
    obtain ⟨c, rfl⟩ := homologyπ_surjective (F.obj L) i b
    have hb' : HomologicalComplex.homologyMap (F.res L K hKL) i ((F.obj L).homologyπ i c) = 0 := hb
    rw [map_homologyπ, homologyπ_eq_zero_iff] at hb'
    obtain ⟨y, hy⟩ := hb'
    rw [iCycles_map] at hy
    obtain ⟨M, hintM, g, b', hb''⟩ :=
      (h K i).2 L hint hKL ((F.obj L).iCycles i c) (d_iCycles_apply _ _ _ _) ⟨y, hy⟩
    refine ⟨M, hintM, g, ?_⟩
    show HomologicalComplex.homologyMap (F.res L M g) i ((F.obj L).homologyπ i c) = 0
    rw [map_homologyπ, homologyπ_eq_zero_iff]
    exact ⟨b', by rw [iCycles_map]; exact hb''⟩

section Compact
variable [CompactSpace X] [T2Space X] (F : KPresheaf X)

theorem total_eq {n : ℕ} (C : CompactCover X n) :
    cechTotal C F = CompactCech.compactTotal C (toHA F) := rfl

theorem refine_eq {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) :
    (cechRefine C D f h F : cechTotal C F ⟶ cechTotal D F) =
      (CompactCech.cechRefine C D f h (toHA F) :
        CompactCech.compactTotal C (toHA F) ⟶ CompactCech.compactTotal D (toHA F)) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechRefine C D f h F).f q x p T = (CompactCech.cechRefine C D f h (toHA F)).f q x p T
  rw [cechRefine_apply, CompactCech.cechRefine_apply]
  rfl

theorem augmentation_eq {n : ℕ} (C : CompactCover X n) :
    (cechAugmentation C F : F.obj ⟨Set.univ, isCompact_univ⟩ ⟶ cechTotal C F) =
      (CompactCech.cechAugmentation C (toHA F) :
        F.obj ⟨Set.univ, isCompact_univ⟩ ⟶ CompactCech.compactTotal C (toHA F)) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => ?_
  show (cechAugmentation C F).f q x p = (CompactCech.cechAugmentation C (toHA F)).f q x p
  cases p with
  | zero =>
    funext T
    rw [cechAugmentation_zero C F q x, CompactCech.cechAugmentation_zero C (toHA F) q x]
    rfl
  | succ p =>
    rw [cechAugmentation_succ C F q x p]
    exact (CompactCech.cechAugmentation_succ C (toHA F) q x p).symm

theorem relations_eq (q : ℤ) :
    (cechRelations F q : Submodule ℚ (CoverSum F q)) =
      (CompactCech.refinementRelations (toHA F) q : Submodule ℚ (CoverSum F q)) := by
  unfold cechRelations CompactCech.refinementRelations
  refine congrArg (Submodule.span ℚ) (Set.ext fun v => ?_)
  constructor
  · rintro ⟨n, m, C, D, f, h, x, hv⟩
    refine ⟨n, m, C, D, f, h, x, hv.trans ?_⟩
    rw [refine_eq F C D f h]
    rfl
  · rintro ⟨n, m, C, D, f, h, x, hv⟩
    refine ⟨n, m, C, D, f, h, x, hv.trans ?_⟩
    rw [refine_eq F C D f h]
    rfl

/-- The two direct-limit models of Čech cohomology. -/
def cechEquiv (q : ℤ) : CechH F q ≃ₗ[ℚ] CompactCech.compactCechH (toHA F) q :=
  Submodule.quotEquivOfEq (cechRelations F q)
    (CompactCech.refinementRelations (toHA F) q : Submodule ℚ (CoverSum F q)) (relations_eq F q)

theorem cechEquiv_mk (q : ℤ) (y : CoverSum F q) :
    cechEquiv F q ((cechRelations F q).mkQ y) =
      (CompactCech.refinementRelations (toHA F) q).mkQ y := rfl

theorem augment_comm (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    cechEquiv F q (cechAugmentH F q x) = CompactCech.augment (toHA F) q x := by
  show cechEquiv F q ((cechRelations F q).mkQ (coverIn F q (trivialCover X)
    (HomologicalComplex.homologyMap (cechAugmentation (trivialCover X) F) q x))) = _
  rw [cechEquiv_mk, augmentation_eq F (trivialCover X)]
  rfl

theorem coeff_eq {G : KPresheaf X} (u : KMap F G) (u' : KArrow (toHA F) (toHA G))
    (hu : ∀ K, u.app K = u'.app K) {n : ℕ} (C : CompactCover X n) :
    (cechCoeffMap C u : cechTotal C F ⟶ cechTotal C G) =
      (CompactCech.cechCoeffMap C u' :
        CompactCech.compactTotal C (toHA F) ⟶ CompactCech.compactTotal C (toHA G)) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechCoeffMap C u).f q x p T = (CompactCech.cechCoeffMap C u').f q x p T
  rw [cechCoeffMap_apply, CompactCech.cechCoeffMap_apply, hu]
  rfl

theorem coefficient_comm {G : KPresheaf X} (u : KMap F G) (u' : KArrow (toHA F) (toHA G))
    (hu : ∀ K, u.app K = u'.app K) (q : ℤ) (z : CechH F q) :
    cechEquiv G q (cechHMap u q z) = CompactCech.coefficient u' q (cechEquiv F q z) := by
  have key : (cechEquiv G q).toLinearMap.comp (cechHMap u q) =
      (CompactCech.coefficient u' q).comp (cechEquiv F q).toLinearMap := by
    apply Submodule.linearMap_qext
    apply DirectSum.linearMap_ext ℚ
    rintro ⟨n, C⟩
    refine LinearMap.ext fun x => ?_
    show cechEquiv G q (cechHMap u q ((cechRelations F q).mkQ (coverIn F q C x))) =
      CompactCech.coefficient u' q (cechEquiv F q ((cechRelations F q).mkQ (coverIn F q C x)))
    rw [cechHMap_in, cechEquiv_mk, cechEquiv_mk, coeff_eq F u u' hu C]
    exact (CompactCech.cechHMap_in u' C q x).symm
  exact LinearMap.congr_fun key z

theorem bijective_of_comm {A B A' B' : Type} (e : A ≃ A') (e' : B ≃ B') (f : A → B) (g : A' → B')
    (h : ∀ a, e' (f a) = g (e a)) (hg : Function.Bijective g) : Function.Bijective f := by
  have hf : f = e'.symm ∘ g ∘ e := by
    funext a
    exact (e'.eq_symm_apply).2 (h a)
  rw [hf]
  exact e'.symm.bijective.comp (hg.comp e.bijective)

theorem pure_toHA (hF : F.isPure) : pureK (toHA F) := by
  obtain ⟨⟨hempty, hmv, hcont⟩, hstalk, hlow⟩ := hF
  refine ⟨⟨fun i => hempty i, hmv, ?_⟩, ?_, ?_⟩
  · intro K i
    exact compactContinuity_of F hcont K i
  · intro x i hi
    exact subsingleton_of_vanishes F _ i (hstalk x i hi)
  · intro x
    obtain ⟨U, N, hU, hx, h⟩ := hlow x
    exact ⟨U, N, hU, hx, fun K hK i hi => subsingleton_of_vanishes F K i (h K hK i hi)⟩

theorem proved (hF : F.isPure) : PhaseOne.Comparison F := by
  intro q
  obtain ⟨_, _, h⟩ := cech_purity_proved
  have H := h ℚ X (toHA F) (pure_toHA F hF) q
  have h1 : Function.Bijective (cechAugmentH F q) :=
    bijective_of_comm (Equiv.refl _) (cechEquiv F q).toEquiv _ _ (augment_comm F q) H.1
  have h2 : Function.Bijective (cechHMap (truncProjection F) q) :=
    bijective_of_comm (cechEquiv F q).toEquiv (cechEquiv (truncPresheaf F) q).toEquiv _ _
      (coefficient_comm F (truncProjection F) (CompactCech.truncArrow (toHA F))
        (fun _ => rfl) q) H.2.1
  have h3 : Function.Bijective (cechHMap (degreeZeroInclusion F) q) :=
    bijective_of_comm (cechEquiv (degreeZeroPresheaf F) q).toEquiv
      (cechEquiv (truncPresheaf F) q).toEquiv _ _
      (coefficient_comm (degreeZeroPresheaf F) (degreeZeroInclusion F)
        (CompactCech.zeroArrow (toHA F)) (fun _ => rfl) q) H.2.2
  refine ⟨h1, h2, h3, ?_⟩
  let e1 := LinearEquiv.ofBijective (cechAugmentH F q) h1
  let e2 := LinearEquiv.ofBijective (cechHMap (truncProjection F) q) h2
  let e3 := LinearEquiv.ofBijective (cechHMap (degreeZeroInclusion F) q) h3
  refine ⟨(e1.trans e2).trans e3.symm, fun z => e3.apply_symm_apply _, fun c hc => ?_⟩
  refine LinearEquiv.ext fun z => h3.1 ?_
  rw [hc z]
  exact (e3.apply_symm_apply _).symm

end Compact
end ImplicitAtlas.Impl.Full.XP.Completion.TwoChart.Cmp
end

