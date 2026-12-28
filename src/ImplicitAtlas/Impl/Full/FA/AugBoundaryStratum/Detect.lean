import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Export
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Components
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.PointDetect
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Boolean
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Main
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Presheaf
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Support

/-!
# Residue detection on a closed codimension one stratum

A cochain below the top stratum which is closed on `≤ s` relative to the strata below `s` is a
relative coboundary there as soon as its values on the saturated flags ending at `s` are
coboundaries at all points of the open strata.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

/-! ## Flags and subposets -/

section Flags

variable {R : Type} [CommRing R] {U T : Type} [PartialOrder U] [Fintype U] [PartialOrder T]
  [Fintype T] (F : Diagram R U)

noncomputable local instance (p : ℕ) : Fintype (BarFlag U p) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun σ : BarFlag U p => (σ : Fin (p + 1) → U))
    DFunLike.coe_injective)

theorem flagComp_gen_of_last_ne (q : ℤ) {k p : ℕ} (τ : BarFlag U k) (σ : BarFlag U p)
    (h : σ (Fin.last p) ≠ τ (Fin.last k)) (x : (flagValue F σ).X (q + (p : ℤ))) :
    flagComp F q τ (flagGen F q σ x) = 0 := by
  by_cases hp : p = k
  · subst hp
    exact flagComp_gen_ne F q τ σ (fun e => h (by rw [e])) x
  · exact flagComp_gen_length F q τ σ hp x

theorem inclSum_gen (e : T ↪o U) (q : ℤ) {p : ℕ} (σ : BarFlag T p)
    (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagGen (restrictDiagram F e) q σ x) = flagGen F q (σ.trans e) x := by
  simp only [inclSum, flagGen, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

theorem flagComp_inclSum_top (e : T ↪o U) (top : U) (hne : ∀ t, e t ≠ top) (q : ℤ)
    (w : flagSum (restrictDiagram F e) q) {k : ℕ} (τ : BarFlag U k) (hτ : τ (Fin.last k) = top) :
    flagComp F q τ (inclSum F e q w) = 0 := by
  induction w using flagSum_gen_induction (restrictDiagram F e) with
  | zero => simp only [map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | gen p σ x =>
    rw [inclSum_gen]
    exact flagComp_gen_of_last_ne F q τ (σ.trans e) (by rw [hτ]; exact hne _) x

theorem mem_range_inclSum (e : T ↪o U) (top : U) (hsurj : ∀ x : U, x ≠ top → ∃ t, e t = x)
    (htop : ∀ x, x ≤ top) (q : ℤ) (z : flagSum F q)
    (hz : ∀ (k : ℕ) (τ : BarFlag U k), τ (Fin.last k) = top → flagComp F q τ z = 0) :
    ∃ w, inclSum F e q w = z := by
  suffices H : ∀ z : flagSum F q, ∃ w, ∀ (k : ℕ) (τ : BarFlag U k),
      flagComp F q τ (z - inclSum F e q w) =
        if τ (Fin.last k) = top then flagComp F q τ z else 0 by
    obtain ⟨w, hw⟩ := H z
    refine ⟨w, ?_⟩
    have h0 : z - inclSum F e q w = 0 := flagSum_ext F fun k τ => by
      rw [hw, map_zero]
      split_ifs with h1
      · exact hz k τ h1
      · rfl
    exact (sub_eq_zero.1 h0).symm
  intro z
  induction z using flagSum_gen_induction F with
  | zero =>
    refine ⟨0, fun k τ => ?_⟩
    simp only [map_zero, sub_zero, ite_self]
  | add a b ha hb =>
    obtain ⟨w1, h1⟩ := ha
    obtain ⟨w2, h2⟩ := hb
    refine ⟨w1 + w2, fun k τ => ?_⟩
    have e1 : a + b - inclSum F e q (w1 + w2) =
        (a - inclSum F e q w1) + (b - inclSum F e q w2) := by
      rw [map_add]
      abel
    rw [e1, map_add, h1, h2, map_add]
    split_ifs
    · rfl
    · exact add_zero _
  | gen p σ x =>
    by_cases hσ : σ (Fin.last p) = top
    · refine ⟨0, fun k τ => ?_⟩
      rw [map_zero, sub_zero]
      split_ifs with h1
      · rfl
      · exact flagComp_gen_of_last_ne F q τ σ (by rw [hσ]; exact Ne.symm h1) x
    · have key : ∃ σ' : BarFlag T p, σ'.trans e = σ := by
        have hall : ∀ i, ∃ t, e t = σ i := fun i => hsurj _ fun hc =>
          hσ (le_antisymm (htop _) (hc.symm.le.trans (σ.monotone (Fin.le_last i))))
        choose f hf using hall
        refine ⟨OrderEmbedding.ofStrictMono f fun i j hij => e.lt_iff_lt.1 ?_,
          DFunLike.ext _ _ fun i => hf i⟩
        rw [hf, hf]
        exact σ.strictMono hij
      obtain ⟨σ', rfl⟩ := key
      refine ⟨flagGen (restrictDiagram F e) q σ' x, fun k τ => ?_⟩
      rw [inclSum_gen, sub_self, map_zero]
      split_ifs with h1
      · exact (flagComp_gen_of_last_ne F q τ (σ'.trans e) (by rw [h1]; exact hσ) x).symm
      · rfl

theorem flagComp_flagHor_gen_zero (q : ℤ) {k m : ℕ} (hm : m ≤ k) (τ : BarFlag U k)
    (σ : BarFlag U m) (x : (flagValue F σ).X (q + (m : ℤ))) :
    flagComp F (q + 1) τ (flagHor F q (flagGen F q σ x)) = 0 := by
  rw [flagComp_flagHor]
  refine Finset.sum_eq_zero fun σ' _ => Finset.sum_eq_zero fun i _ => ?_
  rw [flagComp_gen_length F q σ' σ (by omega)]
  simp only [map_zero, flagGen, smul_zero]

/-- A linear map kills the horizontal part of a component if it kills each of its terms. -/
theorem flagComp_flagHor_zero {M : Type*} [AddCommGroup M] [Module R M] (q : ℤ) {k : ℕ}
    (τ : BarFlag U k) (z : flagSum F q) (Φ : (flagValue F τ).X (q + 1 + (k : ℤ)) →ₗ[R] M)
    (h : ∀ (σ : BarFlag U (k + 1)) (i : Fin (k + 2)), flagFace σ i = τ →
      Φ (flagComp F (q + 1) τ (flagGen F (q + 1) (flagFace σ i)
        (((flagValue F (flagFace σ i)).XIsoOfEq (flag_succ_eq q k)).hom
          ((flagFaceMap F σ i).f (q + ((k + 1 : ℕ) : ℤ)) (flagComp F q σ z))))) = 0) :
    Φ (flagComp F (q + 1) τ (flagHor F q z)) = 0 := by
  rw [flagComp_flagHor, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  by_cases e : flagFace σ i = τ
  · rw [h σ i e, smul_zero]
  · rw [flagComp_gen_ne F _ _ _ e, map_zero, smul_zero]

theorem flagComp_flagD_gen_self (q : ℤ) {k : ℕ} (τ : BarFlag U k)
    (v : (flagValue F τ).X (q + (k : ℤ))) :
    flagComp F (q + 1) τ (flagD F q (flagGen F q τ v)) =
      ((-1 : R) ^ k) • (flagValue F τ).d (q + (k : ℤ)) (q + 1 + (k : ℤ)) v := by
  rw [flagD_apply, map_add, flagComp_flagHor_gen_zero F q le_rfl, flagComp_flagVer,
    flagComp_gen_self]
  exact zero_add _

theorem flagComp_flagD_gen_ne (q : ℤ) {k : ℕ} (τ σ : BarFlag U k) (h : σ ≠ τ)
    (v : (flagValue F σ).X (q + (k : ℤ))) :
    flagComp F (q + 1) τ (flagD F q (flagGen F q σ v)) = 0 := by
  rw [flagD_apply, map_add, flagComp_flagHor_gen_zero F q le_rfl, flagComp_flagVer,
    flagComp_gen_ne F _ _ _ h, map_zero, smul_zero]
  exact zero_add _

theorem flagComp_flagD_gen_lt (q : ℤ) {k m : ℕ} (hm : m < k) (τ : BarFlag U k)
    (σ : BarFlag U m) (v : (flagValue F σ).X (q + (m : ℤ))) :
    flagComp F (q + 1) τ (flagD F q (flagGen F q σ v)) = 0 := by
  rw [flagD_apply, map_add, flagComp_flagHor_gen_zero F q hm.le, flagComp_flagVer,
    flagComp_gen_length F _ _ _ (by omega), map_zero, smul_zero]
  exact zero_add _

/-- A flag one of whose faces ends at the greatest element ends there, and the face does not
delete the last vertex. -/
theorem top_of_face {m : ℕ} (σ : BarFlag U (m + 1)) (τ : BarFlag U m) (i : Fin (m + 2))
    (e : flagFace σ i = τ) (top : U) (htop : ∀ x, x ≤ top) (hτ : τ (Fin.last m) = top) :
    i ≠ Fin.last (m + 1) ∧ σ (Fin.last (m + 1)) = top := by
  have h0 : σ (i.succAbove (Fin.last m)) = top := (congrArg
    (fun f : BarFlag U m => f (Fin.last m)) e).trans hτ
  have hi : i ≠ Fin.last (m + 1) := by
    rintro rfl
    rw [Fin.succAbove_last] at h0
    have h2 : σ (Fin.last m).castSucc < σ (Fin.last (m + 1)) :=
      σ.strictMono (Fin.castSucc_lt_last _)
    rw [h0] at h2
    exact lt_irrefl _ (h2.trans_le (htop _))
  exact ⟨hi, by rwa [Fin.succAbove_ne_last_last hi] at h0⟩

variable (P : U → Prop) (hP : ∀ ⦃a b : U⦄, a ≤ b → P b → P a)

theorem resInr_gen_in (q : ℤ) {p : ℕ} (σ : BarFlag {a // P a} p)
    (x : (flagValue (restrictDiagram F (inP P)) σ).X (q + (p : ℤ))) :
    resInr F P hP q (flagGen F q (σ.trans (inP P)) x) =
      flagGen (restrictDiagram F (inP P)) q σ x := by
  have h : P ((σ.trans (inP P)) (Fin.last p)) := (σ (Fin.last p)).2
  simp only [resInr, flagGen, flagSumIn, flagIn, DirectSum.toModule_lof]
  rw [dif_pos h]
  rfl

theorem resInr_gen_out (q : ℤ) {p : ℕ} (σ : BarFlag U p) (x : (flagValue F σ).X (q + (p : ℤ)))
    (h : ¬ P (σ (Fin.last p))) : resInr F P hP q (flagGen F q σ x) = 0 := by
  simp only [resInr, flagGen, flagSumIn, flagIn, DirectSum.toModule_lof]
  rw [dif_neg h]
  rfl

theorem flagComp_resInr (q : ℤ) {k : ℕ} (τ : BarFlag {a // P a} k) (z : flagSum F q) :
    flagComp (restrictDiagram F (inP P)) q τ (resInr F P hP q z) =
      flagComp F q (τ.trans (inP P)) z := by
  induction z using flagSum_gen_induction F with
  | zero => simp only [map_zero]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ha, hb]
  | gen p σ x =>
    by_cases h : P (σ (Fin.last p))
    · have key : ∃ σ' : BarFlag {a // P a} p, σ'.trans (inP P) = σ :=
        ⟨OrderEmbedding.ofStrictMono (fun i => ⟨σ i, hP (σ.monotone (Fin.le_last i)) h⟩)
          (fun _ _ hij => σ.strictMono hij), DFunLike.ext _ _ fun _ => rfl⟩
      obtain ⟨σ', rfl⟩ := key
      rw [resInr_gen_in]
      by_cases hp : p = k
      · subst hp
        by_cases hs : σ' = τ
        · subst hs
          exact (flagComp_gen_self (restrictDiagram F (inP P)) q σ' x).trans
            (flagComp_gen_self F q (σ'.trans (inP P)) x).symm
        · refine (flagComp_gen_ne (restrictDiagram F (inP P)) q τ σ' hs x).trans
            (flagComp_gen_ne F q (τ.trans (inP P)) (σ'.trans (inP P)) (fun e => hs ?_) x).symm
          exact DFunLike.ext _ _ fun i => Subtype.ext (congrArg (fun f : BarFlag U p => f i) e)
      · exact (flagComp_gen_length (restrictDiagram F (inP P)) q τ σ' hp x).trans
          (flagComp_gen_length F q (τ.trans (inP P)) (σ'.trans (inP P)) hp x).symm
    · rw [resInr_gen_out F P hP q σ x h, map_zero]
      exact (flagComp_gen_of_last_ne F q (τ.trans (inP P)) σ (fun e => h (by
        rw [e]
        exact (τ (Fin.last k)).2)) x).symm

end Flags

/-! ## Transport of exactness -/

section Complexes

variable {R : Type} [CommRing R] {C D E : ComplexOf R}

theorem exact_of_complex_eq (e : C = D) (i j : ℤ) (z : C.X j)
    (h : ∃ y : D.X i, D.d i j y = (eqToHom e).f j z) : ∃ w : C.X i, C.d i j w = z := by
  subst e
  simpa using h

theorem apply_XIso_eq_zero (f : C ⟶ D) (g : D ⟶ E) (hfg : f ≫ g = 0) {n n' : ℤ}
    (hn : n = n') (w : C.X n) : g.f n' ((D.XIsoOfEq hn).hom (f.f n w)) = 0 := by
  subst hn
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hfg n) w
  simpa [HomologicalComplex.XIsoOfEq] using h1

/-- A primitive for `yv` under a chain map gives one for `yv - (hor + s • d bv)` when the map
kills `hor`. -/
theorem primitive_of_hor (Φ : C ⟶ D) {i j : ℤ} (s : R) (bv : C.X i) (zv yv hor ver : C.X j)
    (Y : D.X i) (hz : zv = yv - (hor + ver)) (hver : ver = s • C.d i j bv)
    (hY : D.d i j Y = Φ.f j yv) (hhor : Φ.f j hor = 0) :
    ∃ w : D.X i, D.d i j w = Φ.f j zv := by
  refine ⟨Y - s • Φ.f i bv, ?_⟩
  have hc : D.d i j (Φ.f i bv) = Φ.f j (C.d i j bv) :=
    ConcreteCategory.congr_hom (Φ.comm i j) bv
  simp only [hz, hver, map_sub, map_add, map_smul, hhor, zero_add, hY, hc]

end Complexes

/-! ## The geometric inputs -/

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

section Shifted

variable {R : Type} [CommRing R] {B C D E : HA.ComplexOf R} {k : ℤ}

theorem shifted_exists_d {k i j : ℤ} (z : (shiftCx k E).X j)
    (h : ∃ y : (shiftCx k E).X i, (shiftCx k E).d i j y = z) :
    ∃ w : E.X (i - k), E.d (i - k) (j - k) w = z := h

theorem shifted_comp_f (e : B = shiftCx k C) (f : C ⟶ D) (g : D ⟶ E) (j : ℤ) (v : B.X j) :
    (eqToHom e ≫ AugmentedFlow.shiftMap (f ≫ g) k).f j v =
      g.f (j - k) (f.f (j - k) ((eqToHom e).f j v)) := rfl

theorem exists_shifted_d (e : B = shiftCx k C) (f : C ⟶ D) (g : D ⟶ E) {i n : ℤ}
    (h0 : n - k = 0) (hi : i - k = -1) (u : B.X n)
    (h : ∃ y : E.X (-1), g.f 0 (f.f 0 ((C.XIsoOfEq h0).hom ((eqToHom e).f n u))) = E.d (-1) 0 y) :
    ∃ Y : (shiftCx k E).X i,
      (shiftCx k E).d i n Y = (eqToHom e ≫ AugmentedFlow.shiftMap (f ≫ g) k).f n u := by
  subst e
  have key : ∀ (j j' : ℤ) (hj : j = 0) (_ : j' = -1) (w : C.X j),
      (∃ y : E.X (-1), g.f 0 (f.f 0 ((C.XIsoOfEq hj).hom w)) = E.d (-1) 0 y) →
      ∃ Y : E.X j', E.d j' j Y = g.f j (f.f j w) := by
    intro j j' hj hj' w hw
    subst hj
    subst hj'
    obtain ⟨y, hy⟩ := hw
    exact ⟨y, hy.symm.trans (by simp [HomologicalComplex.XIsoOfEq])⟩
  exact key (n - k) (i - k) h0 hi u (by simpa using h)

end Shifted

/-- A degree zero cocycle of `C_vir(X rel ∂)` which is a coboundary at every interior point is a
coboundary. -/
theorem exact_of_points {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (hlo : GA.LocallyOrientable A)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j = 0)
    (z : ((virtualRel A R h).obj (fullSupport X)).X j)
    (hz : ((virtualRel A R h).obj (fullSupport X)).d j k z = 0)
    (hpt : ∀ y : X, y ∉ A.boundary →
      ∃ v : ((virtualRel A R h).obj (pointK y)).X i,
        ((virtualRel A R h).obj (pointK y)).d i j v =
          ((virtualRel A R h).res (fullSupport X) (pointK y) (Set.subset_univ _)).f j z) :
    ∃ w : ((virtualRel A R h).obj (fullSupport X)).X i,
      ((virtualRel A R h).obj (fullSupport X)).d i j w = z := by
  subst hj
  refine (cls_eq_zero_iff i 0 k hij hjk z hz).1 ?_
  refine virtualRel_eq_zero_of_points A R h hlo _ fun y hy => ?_
  rw [homologyMap_cls]
  exact (cls_eq_zero_iff i 0 k hij hjk _ _).2 (hpt y hy)

/-- Exactness at relative degree zero: transport through a shift and an enlargement of the
atlas, then detect at interior points. -/
theorem sat_generic {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (hlo : GA.LocallyOrientable A)
    {B C : HA.ComplexOf R} (m : ℤ) (e : B = shiftCx m C)
    (f : C ⟶ (virtualRel A R h).obj (fullSupport X)) (hf : HA.isQuasiIso f)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j = m) (v : B.X j)
    (hv : B.d j k v = 0)
    (hpt : ∀ y : X, y ∉ A.boundary →
      ∃ w : (shiftCx m ((virtualRel A R h).obj (pointK y))).X i,
        (shiftCx m ((virtualRel A R h).obj (pointK y))).d i j w =
          (eqToHom e ≫ AugmentedFlow.shiftMap (f ≫ (virtualRel A R h).res (fullSupport X)
            (pointK y) (Set.subset_univ _)) m).f j v) :
    ∃ w : B.X i, B.d i j w = v := by
  subst e
  have hv' : C.d (j - m) (k - m) v = 0 := hv
  have hz := map_cocycle f (j - m) (k - m) v hv'
  obtain ⟨w, hw⟩ := exact_of_points A R h hlo (i - m) (j - m) (k - m) (by omega) (by omega)
    (by omega) _ hz (fun y hy => by
      obtain ⟨u, hu⟩ := hpt y hy
      rw [shifted_comp_f] at hu
      exact shifted_exists_d (k := m) _ ⟨u, by simpa using hu⟩)
  obtain ⟨u, -, hu, -⟩ := coneExact_of_quasiIso f hf (i - m - 1) (i - m) (j - m) (k - m)
    (by omega) (by omega) (by omega) v w hv' hw.symm
  exact ⟨u, hu⟩

variable (c : GeomContext) (t : FlowTriple c.P)

theorem level_of_not_boundary (a : c.F.X.Strata t)
    (y : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl a⟩))
    (hy : y ∉ (closedA c.data t (le_refl a)).boundary) :
    (c.subB.atlas t a).baseStrata.level y.val = ⟨a, le_refl a⟩ := by
  refine le_antisymm y.property ?_
  by_contra hn
  have hlt : (c.subB.atlas t a).baseStrata.level y.val < ⟨a, le_refl a⟩ :=
    lt_of_le_not_le y.property hn
  apply hy
  change (c.subB.atlas t a).chartLevel ∅ ((c.subB.atlas t a).atlas.base y.val) < ⟨a, le_refl a⟩
  rw [(c.subB.atlas t a).agree.2.1]
  exact hlt

/-- The value at a point of the open stratum `a` of a cochain of `(a, b)`. -/
def evalAt {a b : c.F.X.Strata t} (hab : a ≤ b) (hne : ¬ IsTopPair a b)
    (x : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl a⟩)) :
    bdTerm c.data t hab ⟶ shiftCx (a.codim : ℤ)
      ((virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).obj (pointK x)) :=
  eqToHom (bdTerm_of_not c.data t hab hne) ≫
    AugmentedFlow.shiftMap (extendMap c.data t (le_refl a) hab ≫
      (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
        (fullSupport _) (pointK x) (Set.subset_univ _)) (a.codim : ℤ)

/-- A pushforward from a deeper stratum vanishes at the points of the open stratum. -/
theorem pushMap_res {a' a : c.F.X.Strata t} (l : a' ≤ a) (hne : a' ≠ a)
    (x : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl a⟩))
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a, le_refl a⟩) :
    pushMap c.data t l (le_refl a) ≫
      AugmentedFlow.shiftMap ((virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
        (fullSupport _) (pointK x) (Set.subset_univ _)) (a.codim : ℤ) = 0 := by
  rw [pushMap, dif_neg hne]
  refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  have hK : VA.StratumTotal.closedK (c.subB.atlas t a) (pointK x.val) ⟨a, le_refl a⟩ =
      pointK x := by
    apply Subtype.ext
    ext y
    exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
  have h2 : (pointK x).1 ⊆
      (VA.StratumTotal.closedK (c.subB.atlas t a) (pointK x.val) ⟨a, le_refl a⟩).1 := by
    rw [hK]
  change (((virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
      (fullSupport _) (pointK x) (Set.subset_univ _)).f (q - (a.codim : ℤ))).hom
    (pushOp (c.subB.atlas t a) (c.data.valid t a) c.R (c.data.units t a) (fullSupport _)
      (s := ⟨a', l⟩) (t := ⟨a, le_refl a⟩) l ((a'.codim : ℤ) - a.codim)
      (codim_dim t l (le_refl a)) (q - (a'.codim : ℤ)) (q - (a.codim : ℤ)) (by omega) z) = 0
  rw [← (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res_comp
    (fullSupport _) (VA.StratumTotal.closedK (c.subB.atlas t a) (pointK x.val) ⟨a, le_refl a⟩)
    (pointK x) (Set.subset_univ _) h2]
  have h3 : HA.flagSumMap (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.strataRes
        (c.subB.atlas t a) (c.data.valid t a) c.R (c.data.units t a)
        (K := fullSupport _) (L := pointK x.val) (Set.subset_univ _) ⟨a, le_refl a⟩)
        (q - (a.codim : ℤ))
      (pushOp (c.subB.atlas t a) (c.data.valid t a) c.R (c.data.units t a) (fullSupport _)
        (s := ⟨a', l⟩) (t := ⟨a, le_refl a⟩) l ((a'.codim : ℤ) - a.codim)
        (codim_dim t l (le_refl a)) (q - (a'.codim : ℤ)) (q - (a.codim : ℤ)) (by omega) z) = 0 := by
    rw [ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.pushOp_res]
    have hz : HA.flagSumMap
        (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.strataRes
          (c.subB.atlas t a) (c.data.valid t a) c.R (c.data.units t a)
          (K := fullSupport _) (L := pointK x.val) (Set.subset_univ _) ⟨a', l⟩)
        (q - (a'.codim : ℤ)) z = 0 := by
      refine flagSum_ext _ fun k τ => ?_
      rw [map_zero]
      refine ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.partialRel_eq_zero_of_supp
        (closedAtlas (c.subB.atlas t a) (c.data.valid t a) ⟨a', l⟩) c.R _ _
        (VA.StratumTotal.closedK (c.subB.atlas t a) (pointK x.val) ⟨a', l⟩) _ ?_ _
      rintro p ⟨-, y, hy, -⟩
      have e1 : y.val = x.val := hy
      have h1 : (c.subB.atlas t a).baseStrata.level y.val ≤ ⟨a', l⟩ := y.property
      rw [e1, hx] at h1
      exact hne (le_antisymm l h1)
    rw [hz, map_zero]
  refine (congrArg (fun w => (((virtualRel (closedA c.data t (le_refl a)) c.R
    (c.data.units t a)).res (VA.StratumTotal.closedK (c.subB.atlas t a) (pointK x.val)
      ⟨a, le_refl a⟩) (pointK x) h2).f (q - (a.codim : ℤ))).hom w) h3).trans (map_zero _)

/-- The maps of (7.3.4) from a deeper stratum vanish at the points of the open stratum. -/
theorem bdMap_evalAt {a' a b b' : c.F.X.Strata t} (h' : a' ≤ b) (hab : a ≤ b') (l : a' ≤ a)
    (r : b' ≤ b) (hne : a' ≠ a) (h2 : ¬ IsTopPair a b') (h1 : ¬ IsTopPair a' b)
    (x : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl a⟩))
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a, le_refl a⟩) :
    bdMap c.data t h' hab l r ≫ evalAt c t hab h2 x = 0 := by
  have H : relMap c.data t h' hab l r ≫
      AugmentedFlow.shiftMap (extendMap c.data t (le_refl a) hab ≫
        (virtualRel (closedA c.data t (le_refl a)) c.R (c.data.units t a)).res
          (fullSupport _) (pointK x) (Set.subset_univ _)) (a.codim : ℤ) = 0 := by
    have e1 : AugmentedFlow.shiftMap (extendMap c.data t (le_refl a) hab) (a.codim : ℤ) =
        relMap c.data t hab (le_refl a) (le_refl a) hab := by
      rw [relMap, pushMap_self]
      exact (Category.comp_id _).symm
    have e2 : relMap c.data t l (le_refl a) l (le_refl a) =
        AugmentedFlow.shiftMap (extendMap c.data t (l.trans (le_refl a)) (le_refl a)) (a'.codim : ℤ) ≫
          pushMap c.data t l (le_refl a) := rfl
    rw [AugmentedFlow.shiftMap_comp, ← Category.assoc, e1,
      relMap_comp (c.coh t) h' hab (le_refl a) l r (le_refl a) hab,
      ← relMap_comp (c.coh t) h' l (le_refl a) (le_refl a') (hab.trans r) l (le_refl a),
      Category.assoc, e2, Category.assoc, pushMap_res c t l hne x hx, comp_zero, comp_zero]
  rw [bdMap, dif_neg h2]
  simp only [evalAt, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [H, comp_zero]

theorem bdTerm_exact_neg {a b : c.F.X.Strata t} (hab : a ≤ b) (hne : ¬ IsTopPair a b)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j < (a.codim : ℤ))
    (v : (bdTerm c.data t hab).X j) (hv : (bdTerm c.data t hab).d j k v = 0) :
    ∃ w : (bdTerm c.data t hab).X i, (bdTerm c.data t hab).d i j w = v := by
  refine exact_of_complex_eq (bdTerm_of_not c.data t hab hne) i j v ?_
  have hv' := map_cocycle (eqToHom (bdTerm_of_not c.data t hab hne)) j k v hv
  exact relV_exact c t hab (i - a.codim) (j - a.codim) (k - a.codim) (by omega) (by omega)
    (by omega) _ hv'

attribute [local irreducible] ImplicitAtlas.Full.VA.virtualRel
  ImplicitAtlas.Full.FA.AugmentedFlow.extendMap in
theorem bdTerm_exact_sat {a b : c.F.X.Strata t} (hab : a ≤ b) (hne : ¬ IsTopPair a b)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) (hj : j = (a.codim : ℤ))
    (v : (bdTerm c.data t hab).X j) (hv : (bdTerm c.data t hab).d j k v = 0)
    (hpt : ∀ x : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl a⟩),
      (c.subB.atlas t a).baseStrata.level x.val = ⟨a, le_refl a⟩ →
      ∃ y : (shiftCx (a.codim : ℤ) ((virtualRel (closedA c.data t (le_refl a)) c.R
          (c.data.units t a)).obj (pointK x))).X i,
        (shiftCx (a.codim : ℤ) ((virtualRel (closedA c.data t (le_refl a)) c.R
          (c.data.units t a)).obj (pointK x))).d i j y = (evalAt c t hab hne x).f j v) :
    ∃ w : (bdTerm c.data t hab).X i, (bdTerm c.data t hab).d i j w = v := by
  exact sat_generic (closedA c.data t (le_refl a)) c.R (c.data.units t a)
    (locallyOrientable_closedA c t (le_refl a)) (a.codim : ℤ) (bdTerm_of_not c.data t hab hne)
    (extendMap c.data t (le_refl a) hab)
    (AugmentedCoherence.AugQiso.extendMap_quasiIso c.data t (le_refl a) hab) i j k hij hjk hj v hv
    (fun x hx => hpt x (level_of_not_boundary c t a x hx))

/-! ## Flags of proper strata -/

variable {c t} {h : c.F.X.Supp t}

theorem codim_add_le {m : ℕ} (σ : BarFlag (Proper c.F.X h) m) :
    (σ (Fin.last m)).1.codim + m ≤ (σ 0).1.codim := by
  have key : ∀ i : Fin (m + 1), (σ i).1.codim + i.val ≤ (σ 0).1.codim := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hlt : σ j.castSucc < σ j.succ := σ.strictMono (Fin.castSucc_lt_succ j)
      have h2 := Finset.card_lt_card ((proper_lt_iff _ _).1 hlt)
      rw [strata_card_feats, strata_card_feats] at h2
      simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega
  simpa using key (Fin.last m)

theorem proper_max (s : Proper c.F.X h) (hs : s.1.codim = 1) {v : Proper c.F.X h} (hv : s ≤ v) :
    v = s := by
  refine proper_ext (Finset.eq_of_subset_of_card_le ((proper_le_iff s v).1 hv) ?_)
  have h1 := Finset.card_pos.2 (feats_nonempty_of_proper v)
  rw [strata_card_feats c.F.X s.1, hs]
  omega

theorem frontier_of_ne (s : Proper c.F.X h) (x : Proper c.F.X h) (hx : x ≤ s) (hxs : x ≠ s) :
    ∃ v : Proper c.F.X h, ¬ v ≤ s ∧ x < v := by
  have hsub : feats s.1.1 ⊆ feats x.1.1 := (proper_le_iff x s).1 hx
  have hne : ¬ feats x.1.1 ⊆ feats s.1.1 := fun h' =>
    hxs (proper_ext (Finset.Subset.antisymm h' hsub))
  obtain ⟨f, hf, hfs⟩ := Finset.not_subset.1 hne
  obtain ⟨v, hxv, hv⟩ := exists_proper x {f} (Finset.singleton_subset_iff.2 hf)
    (Finset.singleton_nonempty f)
  obtain ⟨g, hg⟩ := feats_nonempty_of_proper s
  refine ⟨v, fun hvs => ?_, lt_of_le_of_ne hxv fun e => ?_⟩
  · have h1 := (proper_le_iff v s).1 hvs hg
    rw [hv, Finset.mem_singleton] at h1
    exact hfs (h1 ▸ hg)
  · have h1 := hsub hg
    rw [e, hv, Finset.mem_singleton] at h1
    exact hfs (h1 ▸ hg)

/-! ## Residue detection -/

attribute [local irreducible] ImplicitAtlas.Full.VA.virtualRel
  ImplicitAtlas.Full.FA.AugmentedFlow.extendMap in
set_option maxHeartbeats 2000000 in
/-- **E3.**  Residue detection on a closed codimension one stratum. -/
theorem residuePoint : ResiduePointStatement := by
  intro c t h s hs κ hex hpt
  have hP : ∀ ⦃x y : {a : c.F.X.Strata t // a ≠ c.top t h}⦄, x ≤ y → y ≤ s → x ≤ s :=
    fun _ _ h1 h2 => h1.trans h2
  letI : ∀ p : ℕ, Fintype (BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} p) :=
    fun p => @Fintype.ofFinite _ (Finite.of_injective
      (fun σ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} p =>
        (σ : Fin (p + 1) → _)) DFunLike.coe_injective)
  set G' := restrictDiagram (c.below t h) (inP (fun x => x ≤ s)) with hG'
  set y := resInr (c.below t h) (fun x => x ≤ s) hP (0 + 1) κ with hy
  set top : {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} := ⟨s, le_refl s⟩ with htopdef
  obtain ⟨e, he⟩ := hex
  have htl : ∀ x : {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s}, x ≤ top := fun x => x.2
  have hfr : ∀ x : {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s}, x ≠ top →
      ∃ z, frontierInP (fun x => x ≤ s) z = x := fun x hx => by
    obtain ⟨v, hv, hlt⟩ := frontier_of_ne (h := h) s x.1 x.2 fun e => hx (Subtype.ext e)
    exact ⟨⟨x.1, x.2, v, hv, hlt⟩, rfl⟩
  have hnf : ∀ z, frontierInP (fun x => x ≤ s) z ≠ top := fun z e => by
    have e1 : z.1 = s := congrArg Subtype.val e
    obtain ⟨-, v, hv, hlt⟩ := z.2
    rw [e1] at hlt
    exact hv (proper_max (h := h) s hs hlt.le).le
  have hdy : ∀ (m : ℕ) (τ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} m),
      τ (Fin.last m) = top → flagComp G' (0 + 1 + 1) τ (flagD G' (0 + 1) y) = 0 := by
    intro m τ hτ
    have key := ((ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue.residue_proved
      (R := c.R) (V := {a : c.F.X.Strata t // a ≠ c.top t h})) (c.below t h) (fun x => x ≤ s) hP
      (0 + 1) κ).2
    let r : flagSum (restrictDiagram G' (frontierInP (fun x => x ≤ s))) (0 + 1 + 1) :=
      resInl (c.below t h) (fun x => x ≤ s) hP (0 + 1) κ
    have e2 : flagD G' (0 + 1) y =
        inclSum G' (frontierInP (fun x => x ≤ s)) (0 + 1 + 1) (e - r) := by
      refine Eq.trans ?_ (map_sub _ _ _).symm
      exact eq_sub_of_add_eq ((add_comm _ _).trans (key.symm.trans he))
    rw [e2]
    exact flagComp_inclSum_top G' _ top hnf _ _ τ hτ
  have step : ∀ (m : ℕ) (b : flagSum G' 0),
      (∀ k, m < k → ∀ τ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} k,
        τ (Fin.last k) = top → flagComp G' (0 + 1) τ (y - flagD G' 0 b) = 0) →
      ∃ b' : flagSum G' 0, ∀ k, m ≤ k →
        ∀ τ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} k,
          τ (Fin.last k) = top → flagComp G' (0 + 1) τ (y - flagD G' 0 b') = 0 := by
    intro m b hb
    have hw : ∀ τ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} m,
        τ (Fin.last m) = top → ∃ w : (flagValue G' τ).X (0 + (m : ℤ)),
          (flagValue G' τ).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) w =
            flagComp G' (0 + 1) τ (y - flagD G' 0 b) := by
      intro τ hτ
      have hcl : flagComp G' (0 + 1 + 1) τ (flagVer G' (0 + 1) (y - flagD G' 0 b)) = 0 := by
        have h1 : flagComp G' (0 + 1 + 1) τ (flagD G' (0 + 1) (y - flagD G' 0 b)) = 0 := by
          have e3 : flagD G' (0 + 1) (y - flagD G' 0 b) = flagD G' (0 + 1) y := by
            rw [map_sub, flagD_sq, sub_zero]
          rw [e3]
          exact hdy m τ hτ
        have h2 : flagComp G' (0 + 1 + 1) τ (flagHor G' (0 + 1) (y - flagD G' 0 b)) = 0 := by
          refine flagComp_flagHor_zero G' (0 + 1) τ _ LinearMap.id fun σ i e4 => ?_
          have hσ := (top_of_face σ τ i e4 top htl hτ).2
          rw [hb (m + 1) (by omega) σ hσ]
          simp only [map_zero, flagGen]
        rw [flagD_apply, map_add, h2] at h1
        exact (zero_add _).symm.trans h1
      have hv : (flagValue G' τ).d (0 + 1 + (m : ℤ)) (0 + 1 + 1 + (m : ℤ))
          (flagComp G' (0 + 1) τ (y - flagD G' 0 b)) = 0 := by
        rw [flagComp_flagVer] at hcl
        exact (IsUnit.smul_eq_zero (isUnit_one.neg.pow m)).1 hcl
      have hab : (τ 0).1.1 ≤ (τ (Fin.last m)).1.1 := τ.monotone (Fin.zero_le _)
      have hne : ¬ IsTopPair (τ 0).1.1 (τ (Fin.last m)).1.1 :=
        not_isTopPair_proper c t h _ _ (τ 0).1.2
      have hcod : m + 1 ≤ (τ 0).1.1.codim := by
        have h1 := codim_add_le (h := h) (τ.trans (inP (fun x => x ≤ s)))
        have e5 : (τ.trans (inP (fun x => x ≤ s))) (Fin.last m) = s := congrArg Subtype.val hτ
        rw [e5, hs] at h1
        have h3 : 1 + m ≤ (τ 0).1.1.codim := h1
        omega
      rcases hcod.lt_or_eq with hlt | heq
      · exact bdTerm_exact_neg c t hab hne (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) (0 + 1 + 1 + (m : ℤ))
          (by omega) (by omega) (by omega) _ hv
      · refine bdTerm_exact_sat c t hab hne (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) (0 + 1 + 1 + (m : ℤ))
          (by omega) (by omega) (by omega) _ hv fun x hx => ?_
        have e5 : (τ.trans (inP (fun x => x ≤ s))) (Fin.last m) = s := congrArg Subtype.val hτ
        have hpt' := hpt m (τ.trans (inP (fun x => x ≤ s))) e5 heq.symm x hx
        obtain ⟨Y, hY⟩ : ∃ Y : (shiftCx ((τ 0).1.1.codim : ℤ) ((virtualRel
              (closedA c.data t (le_refl (τ 0).1.1)) c.R
              (c.data.units t (τ 0).1.1)).obj (pointK x))).X (0 + (m : ℤ)),
            (shiftCx ((τ 0).1.1.codim : ℤ) ((virtualRel
              (closedA c.data t (le_refl (τ 0).1.1)) c.R
              (c.data.units t (τ 0).1.1)).obj (pointK x))).d (0 + (m : ℤ)) (0 + 1 + (m : ℤ)) Y =
              (evalAt c t hab hne x).f (0 + 1 + (m : ℤ)) (flagComp G' (0 + 1) τ y) := by
          rw [show flagComp G' (0 + 1) τ y =
            flagComp (c.below t h) (0 + 1) (τ.trans (inP (fun x => x ≤ s))) κ from
              flagComp_resInr (c.below t h) (fun x => x ≤ s) hP (0 + 1) τ κ]
          unfold evalAt
          exact exists_shifted_d (bdTerm_of_not c.data t hab hne)
            (extendMap c.data t (le_refl (τ 0).1.1) hab)
            ((virtualRel (closedA c.data t (le_refl (τ 0).1.1)) c.R
              (c.data.units t (τ 0).1.1)).res (fullSupport _) (pointK x) (Set.subset_univ _))
            (by omega) (by omega)
            (flagComp (c.below t h) (0 + 1) (τ.trans (inP (fun x => x ≤ s))) κ) hpt'
        have hhor : (evalAt c t hab hne x).f (0 + 1 + (m : ℤ))
            (flagComp G' (0 + 1) τ (flagHor G' 0 b)) = 0 := by
          refine flagComp_flagHor_zero G' 0 τ b
            ((evalAt c t hab hne x).f (0 + 1 + (m : ℤ))).hom fun σ i e4 => ?_
          obtain ⟨hi, hσ⟩ := top_of_face σ τ i e4 top htl hτ
          by_cases h0 : i = 0
          · subst h0
            subst e4
            rw [flagComp_gen_self]
            have hlt01 : σ 0 < σ (Fin.succ 0) := σ.strictMono (Fin.succ_pos 0)
            refine apply_XIso_eq_zero (flagFaceMap G' σ 0) (evalAt c t hab hne x) ?_ _ _
            exact bdMap_evalAt c t _ hab _ _ (ne_of_lt hlt01) hne
              (not_isTopPair_proper c t h _ _ (σ 0).1.2) x hx
          · exfalso
            have e6 : σ 0 = τ 0 := by
              rw [← e4]
              change σ 0 = σ (i.succAbove 0)
              rw [Fin.succAbove_ne_zero_zero h0]
            have h1 := codim_add_le (h := h) (σ.trans (inP (fun x => x ≤ s)))
            have e7 : (σ.trans (inP (fun x => x ≤ s))) (Fin.last (m + 1)) = s :=
              congrArg Subtype.val hσ
            rw [e7, hs] at h1
            have h3 : 1 + (m + 1) ≤ (σ 0).1.1.codim := h1
            rw [e6] at h3
            omega
        exact primitive_of_hor (C := flagValue G' τ) (evalAt c t hab hne x) ((-1 : c.R) ^ m)
          (flagComp G' 0 τ b) (flagComp G' (0 + 1) τ (y - flagD G' 0 b))
          (flagComp G' (0 + 1) τ y) (flagComp G' (0 + 1) τ (flagHor G' 0 b))
          (flagComp G' (0 + 1) τ (flagVer G' 0 b)) Y
          (by rw [map_sub, flagD_apply, map_add]) (flagComp_flagVer G' 0 τ b) hY hhor
    choose w hw using hw
    refine ⟨b + ∑ τ : {τ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} m //
        τ (Fin.last m) = top}, flagGen G' 0 τ.1 (((-1 : c.R) ^ m) • w τ.1 τ.2),
      fun k hk τ' hτ' => ?_⟩
    have e3 : ∀ B : flagSum G' 0, y - flagD G' 0 (b + B) = (y - flagD G' 0 b) - flagD G' 0 B :=
      fun B => by rw [map_add, sub_add_eq_sub_sub]
    rw [e3, map_sub, sub_eq_zero, map_sum, map_sum]
    rcases hk.lt_or_eq with hlt | heq
    · rw [hb k hlt τ' hτ']
      symm
      exact Finset.sum_eq_zero fun τ _ => flagComp_flagD_gen_lt G' 0 hlt τ' τ.1 _
    · subst heq
      rw [Finset.sum_eq_single (⟨τ', hτ'⟩ : {τ : BarFlag _ m // τ (Fin.last m) = top})]
      · rw [flagComp_flagD_gen_self, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
          one_pow, one_smul]
        exact (hw τ' hτ').symm
      · intro τ _ hτne
        exact flagComp_flagD_gen_ne G' 0 τ' τ.1 (fun e8 => hτne (Subtype.ext e8)) _
      · exact fun hm => absurd (Finset.mem_univ _) hm
  have fin : ∀ n m : ℕ, m + n = Fintype.card {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} →
      ∃ b : flagSum G' 0, ∀ k, m ≤ k →
        ∀ τ : BarFlag {x : {a : c.F.X.Strata t // a ≠ c.top t h} // x ≤ s} k,
          τ (Fin.last k) = top → flagComp G' (0 + 1) τ (y - flagD G' 0 b) = 0 := by
    intro n
    induction n with
    | zero =>
      intro m hm
      refine ⟨0, fun k hk τ _ => ?_⟩
      have h1 := Fintype.card_le_of_injective τ τ.injective
      rw [Fintype.card_fin] at h1
      omega
    | succ n ih =>
      intro m hm
      obtain ⟨b, hb⟩ := ih (m + 1) (by omega)
      exact step m b fun k hk => hb k hk
  obtain ⟨b, hb⟩ := fin _ 0 (zero_add _)
  obtain ⟨a, ha⟩ := mem_range_inclSum G' (frontierInP (fun x => x ≤ s)) top hfr htl (0 + 1)
    (y - flagD G' 0 b) fun k τ hτ => hb k (Nat.zero_le _) τ hτ
  refine ⟨a, b, ?_⟩
  change y = inclSum G' (frontierInP (fun x => x ≤ s)) (0 + 1) a + flagD G' 0 b
  rw [ha, sub_add_cancel]

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end
