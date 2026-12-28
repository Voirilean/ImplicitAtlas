import ImplicitAtlas.Specs.Full.FA.AugCornerTransport

/-!
The reference value of a class (Pardon (4.3.1) read at one chart point) does not change under an
isomorphism of the charts compatible with the two references.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open scoped TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Maps of local homology in a fixed degree -/

section Line

variable (R : Type) [CommRing R] {B C D : Type} [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace D]

/-- The map of relative homology induced by a map of pairs, between equal degrees. -/
def lineT (S : Set B) (T : Set C) (f : C(B, C)) (h : Set.MapsTo f S T) {n m : ℕ} (hnm : n = m) :
    (HA.singularPair R S).homology n ⟶ (HA.singularPair R T).homology m :=
  HomologicalComplex.homologyMap (HA.pairMap R S T f h) n ≫ eqToHom (by rw [hnm])

theorem lineT_comp (S : Set B) (T : Set C) (U : Set D) (f : C(B, C)) (g : C(C, D))
    (h : Set.MapsTo f S T) (h' : Set.MapsTo g T U) {n m k : ℕ} (hnm : n = m) (hmk : m = k) :
    lineT R S T f h hnm ≫ lineT R T U g h' hmk =
      lineT R S U (g.comp f) (h'.comp h) (hnm.trans hmk) := by
  subst hnm hmk
  unfold lineT
  simp only [eqToHom_refl, Category.comp_id]
  rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]

theorem lineT_congr (S : Set B) (T : Set C) {f g : C(B, C)} (e : f = g) (h : Set.MapsTo f S T)
    (h' : Set.MapsTo g S T) {n m : ℕ} (hnm : n = m) :
    lineT R S T f h hnm = lineT R S T g h' hnm := by
  subst e
  rfl

theorem lineT_comp_eq (S : Set B) (T : Set C) (U : Set D) (f : C(B, C)) (g : C(C, D))
    (k : C(B, D)) (h : Set.MapsTo f S T) (h' : Set.MapsTo g T U) (hk : Set.MapsTo k S U)
    {n m l : ℕ} (hnm : n = m) (hml : m = l) (hnl : n = l) (e : ∀ x, g (f x) = k x) :
    lineT R S T f h hnm ≫ lineT R T U g h' hml = lineT R S U k hk hnl := by
  rw [lineT_comp]
  exact lineT_congr R S U (ContinuousMap.ext e) _ _ _

theorem relCoeff_pairMap (S : Set B) (T : Set C) (f : C(B, C)) (h : Set.MapsTo f S T) (n : ℕ)
    (c : (HA.singularPair ℤ S).X n) :
    relCoeff ℤ R T n (((HA.pairMap ℤ S T f h).f n).hom c) =
      ((HA.pairMap R S T f h).f n).hom (relCoeff ℤ R S n c) := by
  obtain ⟨x, rfl⟩ := pairProj_surjective ℤ S n c
  have key : ∀ (K : Type) [CommRing K] (z : ((HA.singularFunctor K).obj (TopCat.of B)).X n),
      ((HA.pairMap K S T f h).f n).hom (((HA.singularPairProj K S).f n).hom z) =
        ((HA.singularPairProj K T).f n).hom
          ((((HA.singularFunctor K).map (X := TopCat.of B) (Y := TopCat.of C) f).f n).hom z) := by
    intro K _ z
    have e := HomologicalComplex.congr_hom (HA.pairMap_proj K S T f h) n
    exact ConcreteCategory.congr_hom e z
  rw [key ℤ, relCoeff_proj, relCoeff_proj, key R]
  refine congrArg (((HA.singularPairProj R T).f n).hom) ?_
  exact (finsuppCoeff_mapDomain ℤ R
    ((TopCat.toSSet.map (X := TopCat.of B) (Y := TopCat.of C) f).app
      (Opposite.op (SimplexCategory.mk n))) x).symm

theorem coeffClass_lineT (S : Set B) (T : Set C) (f : C(B, C)) (h : Set.MapsTo f S T) {n m : ℕ}
    (hnm : n = m) (c : (HA.singularPair ℤ S).homology n)
    (c' : (HA.singularPair R S).homology n) (hc : GA.IsCoeffClass R S n c c') :
    GA.IsCoeffClass R T m ((lineT ℤ S T f h hnm).hom c) ((lineT R S T f h hnm).hom c') := by
  subst hnm
  obtain ⟨z, z', h1, h2, h3⟩ := hc
  have key : ∀ (K : Type) [CommRing K] (w : (HA.singularPair K S).cycles n),
      ((HA.singularPair K T).homologyπ n).hom
          ((HomologicalComplex.cyclesMap (HA.pairMap K S T f h) n).hom w) =
        (lineT K S T f h rfl).hom (((HA.singularPair K S).homologyπ n).hom w) := by
    intro K _ w
    unfold lineT
    rw [eqToHom_refl, Category.comp_id]
    exact (ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (HA.pairMap K S T f h) n) w).symm
  have key' : ∀ (K : Type) [CommRing K] (w : (HA.singularPair K S).cycles n),
      ((HA.singularPair K T).iCycles n).hom
          ((HomologicalComplex.cyclesMap (HA.pairMap K S T f h) n).hom w) =
        ((HA.pairMap K S T f h).f n).hom (((HA.singularPair K S).iCycles n).hom w) := by
    intro K _ w
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (HA.pairMap K S T f h) n) w
  refine ⟨(HomologicalComplex.cyclesMap (HA.pairMap ℤ S T f h) n).hom z,
    (HomologicalComplex.cyclesMap (HA.pairMap R S T f h) n).hom z', ?_, ?_, ?_⟩
  · rw [key ℤ, h1]
  · rw [key R, h2]
  · rw [key' R, key' ℤ, h3, relCoeff_pairMap]

end Line

/-! ### The reference value with an explicit index set of the reference chart -/

section Value

variable {X Z ι μ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [DecidableEq ι] [Fintype ι] [DecidableEq μ]
  {d d' : ℤ}

/-- `RefValue` with the chart `T` of the reference and the chart map `mI` given directly. -/
def RV (A : GA.Atlas X ι d) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O) (I : Finset ι)
    (T : Finset μ) (g : ι → μ) (hg : ∀ a : ↥I, g a.1 ∈ T)
    (mI : C(A.charts.space I, pA.charts.space T)) (p : Z) (sx : R ⊗[ℤ] ↥(O.fiber p))
    (y : A.Regular I) (hy : y.val ∉ A.charts.bd I) (w : GA.ObsLine A.lab I R)
    (c : GA.interiorLine A I y R) : Prop :=
  ∃ (g0 : O.fiber p) (r : R), sx = r ⊗ₜ[ℤ] g0 ∧
  ∃ (y' : pA.Regular T) (_ : y'.val = mI y.val)
    (hf' : GA.Foot pA.transitions ∅ T y'.val (pA.base p))
    (hy' : y'.val ∉ pA.charts.bd T)
    (φ : C(GA.E A.lab I, GA.E pA.lab T))
    (_ : ∀ v (a : ↥I), HEq (φ v ⟨g a.1, hg a⟩) (v a))
    (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE A.lab I = GA.dimE pA.lab T)
    (χ : C(A.Regular I, pA.Regular T))
    (_ : ∀ z, (χ z).val = mI z.val) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
    (hn : GA.regDim A I = GA.regDim pA T)
    (wz : GA.ObsLine A.lab I ℤ)
    (cz : GA.chartLine A I y ℤ)
    (cR : GA.interiorLine A I y R),
    (interiorLineMap _ _ χ hχ hy hy' hn).hom cz =
        e T p y' hf' g0 ((obsLineMap φ hφ hd).hom wz) ∧
      GA.IsCoeffClass R {0}ᶜ (GA.dimE A.lab I) wz w ∧
      GA.IsCoeffClass R {y}ᶜ (GA.regDim A I)
        ((eqToHom (GA.chartLine_of_not_bd _ I y hy ℤ)).hom cz) cR ∧
      c = r • cR

variable (R : Type) [CommRing R] (pA : GA.Atlas Z μ d') (O : GA.OrientationSystem Z ℤ)
  (e : GA.OrientationIdentification pA ℤ O)

theorem refValue_iff_RV (A : GA.Atlas X ι d) (f : ι → μ)
    (m : ∀ I : Finset ι, C(A.charts.space I, pA.charts.space (I.image f))) (p : Z)
    (sx : R ⊗[ℤ] ↥(O.fiber p)) (I : Finset ι) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) :
    RefValue A R pA O e f m p sx I y hy w c ↔
      RV A R pA O e I (I.image f) f (fun a => Finset.mem_image_of_mem f a.2) (m I) p sx y hy
        w c :=
  Iff.rfl

theorem RV_cast (A : GA.Atlas X ι d) (I : Finset ι) (T T' : Finset μ) (h : T = T')
    (g : ι → μ) (hg : ∀ a : ↥I, g a.1 ∈ T) (hg' : ∀ a : ↥I, g a.1 ∈ T')
    (mI : C(A.charts.space I, pA.charts.space T))
    (mI' : C(A.charts.space I, pA.charts.space T')) (hm : ∀ z, HEq (mI z) (mI' z)) (p : Z)
    (sx : R ⊗[ℤ] ↥(O.fiber p)) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R) :
    RV A R pA O e I T g hg mI p sx y hy w c → RV A R pA O e I T' g hg' mI' p sx y hy w c := by
  subst h
  have : mI = mI' := ContinuousMap.ext fun z => eq_of_heq (hm z)
  subst this
  exact id

variable {Y κ : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq κ]
  [Fintype κ] {e' : ℤ}

/-- The change of chart of obstruction lines. -/
def obsT (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e') (I : Finset ι) (J : Finset κ)
    (ψ : GA.E A.lab I ≃ₜ GA.E B.lab J) (hψ : Set.MapsTo ψ {0}ᶜ {0}ᶜ)
    (hd : GA.dimE A.lab I = GA.dimE B.lab J) (K : Type) [CommRing K] :
    GA.ObsLine A.lab I K ⟶ GA.ObsLine B.lab J K :=
  lineT K {0}ᶜ {0}ᶜ ⟨ψ, ψ.continuous⟩ hψ hd

/-- The change of chart of local orientation lines at interior regular points. -/
def pointT (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e') (I : Finset ι) (J : Finset κ)
    (τ : C(A.Regular I, B.Regular J)) (y : A.Regular I) (y'' : B.Regular J)
    (hτ : Set.MapsTo τ {y}ᶜ {y''}ᶜ) (hn : GA.regDim A I = GA.regDim B J) (K : Type)
    [CommRing K] : GA.interiorLine A I y K ⟶ GA.interiorLine B J y'' K :=
  lineT K {y}ᶜ {y''}ᶜ τ hτ hn

omit [Fintype ι] [Fintype κ] in
theorem interiorLineMap_eq (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e') (I : Finset ι)
    (J : Finset κ) (τ : C(A.Regular I, B.Regular J)) (y : A.Regular I) (y'' : B.Regular J)
    (hτ : Set.MapsTo τ {y}ᶜ {y''}ᶜ) (hb : y.val ∉ A.charts.bd I) (hb' : y''.val ∉ B.charts.bd J)
    (hn : GA.regDim A I = GA.regDim B J) :
    interiorLineMap A B τ hτ hb hb' hn =
      eqToHom (GA.chartLine_of_not_bd A I y hb ℤ) ≫ pointT A B I J τ y y'' hτ hn ℤ ≫
        eqToHom (GA.chartLine_of_not_bd B J y'' hb' ℤ).symm := by
  unfold interiorLineMap pointT lineT
  simp only [Category.assoc, eqToHom_trans]

/-- **The reference value is invariant under a change of charts.** -/
theorem RV_transfer (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e') (I : Finset ι) (J : Finset κ)
    (T : Finset μ) (g : ι → μ) (hg : ∀ a : ↥I, g a.1 ∈ T) (g' : κ → μ)
    (hg' : ∀ b : ↥J, g' b.1 ∈ T) (mI : C(A.charts.space I, pA.charts.space T))
    (mJ : C(B.charts.space J, pA.charts.space T)) (τ : C(A.Regular I, B.Regular J))
    (χ' : C(B.Regular J, pA.Regular T)) (hχ'0 : ∀ z, (χ' z).val = mJ z.val)
    (hinj : Function.Injective mJ) (hm : ∀ z, mJ (τ z).val = mI z.val)
    (ψ : GA.E A.lab I ≃ₜ GA.E B.lab J) (hψ0 : ψ 0 = 0)
    (hψ : ∀ (v : GA.E A.lab I) (b : ↥J), ∃ a : ↥I, g a.1 = g' b.1 ∧ HEq (ψ v b) (v a))
    (hd : GA.dimE A.lab I = GA.dimE B.lab J) (hn : GA.regDim A I = GA.regDim B J) (p : Z)
    (sx : R ⊗[ℤ] ↥(O.fiber p)) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I)
    (hy'' : (τ y).val ∉ B.charts.bd J) (w : GA.ObsLine A.lab I R)
    (c : GA.interiorLine A I y R) (hψm : Set.MapsTo ψ {0}ᶜ {0}ᶜ)
    (hτm : Set.MapsTo τ {y}ᶜ {τ y}ᶜ)
    (h : RV A R pA O e I T g hg mI p sx y hy w c) :
    RV B R pA O e J T g' hg' mJ p sx (τ y) hy'' ((obsT A B I J ψ hψm hd R).hom w)
      ((pointT A B I J τ y (τ y) hτm hn R).hom c) := by
  obtain ⟨g0, r, hsx, y', hy'v, hf', hy', φ, hφ0, hφ, hd', χ, hχ0, hχ, hn', wz, cz, cR,
    h1, h2, h3, h4⟩ := h
  let ψi : C(GA.E B.lab J, GA.E A.lab I) := ⟨ψ.symm, ψ.symm.continuous⟩
  have hψs0 : ψ.symm 0 = 0 :=
    (congrArg (fun u => ψ.symm u) hψ0.symm).trans (ψ.symm_apply_apply 0)
  have hψi : Set.MapsTo ψi {0}ᶜ {0}ᶜ := by
    intro u hu hh
    apply hu
    have h0 : ψ.symm u = 0 := Set.mem_singleton_iff.mp hh
    have h1 : ψ (ψ.symm u) = ψ 0 := congrArg (fun v => ψ v) h0
    exact Set.mem_singleton_iff.mpr (((ψ.apply_symm_apply u).symm.trans h1).trans hψ0)
  have hχ' : Set.MapsTo χ' {τ y}ᶜ {y'}ᶜ := by
    intro z hz hh
    apply hz
    have h0 : χ' z = y' := Set.mem_singleton_iff.mp hh
    have h1 : mJ z.val = mJ (τ y).val := by
      rw [← hχ'0, h0, hy'v, hm]
    exact Set.mem_singleton_iff.mpr (Subtype.ext (hinj h1))
  have hχτ : ∀ z, χ' (τ z) = χ z := fun z =>
    Subtype.ext ((hχ'0 _).trans ((hm z).trans (hχ0 z).symm))
  have hφ' : Set.MapsTo (φ.comp ψi) {0}ᶜ {0}ᶜ := hφ.comp hψi
  refine ⟨g0, r, hsx, y', ?_, hf', hy', φ.comp ψi, ?_, hφ', hd.symm.trans hd', χ', hχ'0,
    hχ', hn.symm.trans hn', (obsT A B I J ψ hψm hd ℤ).hom wz,
    (interiorLineMap A B τ hτm hy hy'' hn).hom cz,
    (pointT A B I J τ y (τ y) hτm hn R).hom cR, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    exact hy'v
  · intro v b
    obtain ⟨u, rfl⟩ := ψ.surjective v
    obtain ⟨a, hga, hav⟩ := hψ u b
    have e1 : (φ.comp ψi) (ψ u) = φ u := congrArg φ (ψ.symm_apply_apply u)
    rw [e1]
    have e2 : (⟨g' b.1, hg' b⟩ : ↥T) = ⟨g a.1, hg a⟩ := Subtype.ext hga.symm
    rw [e2]
    exact (hφ0 u a).trans hav.symm
  · have hpt : pointT A B I J τ y (τ y) hτm hn ℤ ≫
        pointT B pA J T χ' (τ y) y' hχ' (hn.symm.trans hn') ℤ =
        pointT A pA I T χ y y' hχ hn' ℤ :=
      lineT_comp_eq ℤ {y}ᶜ {τ y}ᶜ {y'}ᶜ τ χ' χ hτm hχ' hχ hn
        (hn.symm.trans hn') hn' hχτ
    have hcomp : interiorLineMap A B τ hτm hy hy'' hn ≫
        interiorLineMap B pA χ' hχ' hy'' hy' (hn.symm.trans hn') =
        interiorLineMap A pA χ hχ hy hy' hn' := by
      rw [interiorLineMap_eq A B I J τ y (τ y) hτm hy hy'' hn,
        interiorLineMap_eq B pA J T χ' (τ y) y' hχ' hy'' hy' (hn.symm.trans hn'),
        interiorLineMap_eq A pA I T χ y y' hχ hy hy' hn', ← hpt]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hobs : obsT A B I J ψ hψm hd ℤ ≫ obsLineMap (φ.comp ψi) hφ' (hd.symm.trans hd') =
        obsLineMap φ hφ hd' :=
      lineT_comp_eq ℤ {0}ᶜ {0}ᶜ {0}ᶜ ⟨ψ, ψ.continuous⟩ (φ.comp ψi) φ hψm hφ' hφ hd
        (hd.symm.trans hd') hd' (fun z => by simp [ψi])
    have a1 := ConcreteCategory.congr_hom hcomp cz
    have a2 := ConcreteCategory.congr_hom hobs wz
    refine a1.trans (h1.trans ?_)
    exact congrArg (fun u => e T p y' hf' g0 u) a2.symm
  · exact coeffClass_lineT R {0}ᶜ {0}ᶜ ⟨ψ, ψ.continuous⟩ hψm hd wz w h2
  · have hcz : (eqToHom (GA.chartLine_of_not_bd B J (τ y) hy'' ℤ)).hom
          ((interiorLineMap A B τ hτm hy hy'' hn).hom cz) =
        (lineT ℤ {y}ᶜ {τ y}ᶜ τ hτm hn).hom
          ((eqToHom (GA.chartLine_of_not_bd A I y hy ℤ)).hom cz) := by
      have hh : interiorLineMap A B τ hτm hy hy'' hn ≫
            eqToHom (GA.chartLine_of_not_bd B J (τ y) hy'' ℤ) =
          eqToHom (GA.chartLine_of_not_bd A I y hy ℤ) ≫
            pointT A B I J τ y (τ y) hτm hn ℤ := by
        rw [interiorLineMap_eq A B I J τ y (τ y) hτm hy hy'' hn]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      have := ConcreteCategory.congr_hom hh cz
      exact this
    rw [hcz]
    exact coeffClass_lineT R {y}ᶜ {τ y}ᶜ τ hτm hn _ cR h3
  · rw [h4]
    exact map_smul (pointT A B I J τ y (τ y) hτm hn R).hom r cR

end Value

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerGeneral

end
