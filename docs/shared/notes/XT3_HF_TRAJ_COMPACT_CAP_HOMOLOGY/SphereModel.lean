import ImplicitAtlas.Specs.Full.AN.Floer.SmoothBuilding
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassHomotopy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover.CapOps
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison

set_option synthInstance.maxHeartbeats 200000

/-!
# Fundamental class of `AN.RiemannSphere` and capped-cylinder homology decomposition

Proves:
1. Uniqueness of `AN.IsFundamentalClass` on any `AN.NormalizingSurface`.
2. Continuity of `AN.sphereParam` and that `sphereParamCycle` represents the unique fundamental
   class `sphereFundClass` of `AN.riemannSphereSurface`, pushing forward via `chainToFloer`
   literally to `AN.sphereChain f`.
3. Decomposition of `AN.RiemannSphere` into bottom disk `B⁻`, middle annulus `A`, and top disk
   `B⁺`, showing `relClass decompChain = sphereFundClass` in `H₂(AN.RiemannSphere; ℤ)`.
4. Universal capped-sphere chain identity `sphereChain_stdCappedSphere` and the null-homotopy
   corollary `extendCap_annulus_homology` for `CapOps.extendCap`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology unitInterval
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovBubbling
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Cover
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

/-! ### Uniqueness of fundamental class and functoriality -/

theorem homologyMap_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : C(A, B)) (g : C(B, C)) (k : ℕ) (x : Homology k A) :
    homologyMap (g.comp f) k x = homologyMap g k (homologyMap f k x) := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rcases a with ⟨c, hc⟩
    change relClass (pushChain (g.comp f) k c) _ =
      relClass (pushChain g k (pushChain f k c)) _
    congr 1
    have hcomp : (fun x : Simplex k A => (g.comp f).comp x) =
        (fun y => g.comp y) ∘ (fun x => f.comp x) := by
      funext x
      exact ContinuousMap.comp_assoc g f x
    simp only [pushChain, Finsupp.lmapDomain_apply, hcomp, Finsupp.mapDomain_comp]

theorem fundamentalClass_unique (S : AN.NormalizingSurface)
    {c₁ c₂ : Homology 2 S.carrier}
    (h₁ : AN.IsFundamentalClass S c₁) (h₂ : AN.IsFundamentalClass S c₂) :
    c₁ = c₂ := by
  obtain ⟨_, hLoc, hDet⟩ := ClassCollapseSurface.Basic.proved S
  have hsub : c₁ - c₂ = 0 := by
    refine hDet Set.univ (fun x => ⟨x, Set.mem_univ x, mem_connectedComponent⟩) (c₁ - c₂) ?_
    intro p _
    rw [map_sub, hLoc p (h₁ p) (h₂ p), sub_self]
  exact sub_eq_zero.mp hsub

theorem riemannSphere_connected : PreconnectedSpace AN.RiemannSphere := by
  refine ⟨?_⟩
  have hd : Dense (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    have hne : (Set.univ : Set ℂ).Nonempty := ⟨0, Set.mem_univ 0⟩
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun x => ?_
    induction x using OnePoint.rec with
    | coe z => exact subset_closure ⟨z, rfl⟩
    | infty =>
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map, coclosedCompact_eq_cocompact,
        Filter.mem_cocompact] at hU
      obtain ⟨⟨K, hK, hKs⟩, _⟩ := hU
      have hnot : ¬ (Set.univ : Set ℂ) ⊆ K := fun h => by
        have hc : IsCompact (Set.univ : Set ℂ) := hK.of_isClosed_subset isClosed_univ h
        have : CompactSpace ℂ := ⟨hc⟩
        exact not_compactSpace_iff.mpr inferInstance this
      obtain ⟨z, _, hzK⟩ := Set.not_subset.mp hnot
      exact ⟨OnePoint.some z, hKs hzK, ⟨z, rfl⟩⟩
  have hconn : IsConnected (Set.range (OnePoint.some : ℂ → AN.RiemannSphere)) := by
    rw [← Set.image_univ]
    exact isConnected_univ.image OnePoint.some OnePoint.continuous_coe.continuousOn
  have huniv : IsPreconnected (closure (Set.range (OnePoint.some : ℂ → AN.RiemannSphere))) :=
    hconn.isPreconnected.closure
  rwa [hd.closure_eq] at huniv

theorem riemannSphere_eq_of_absToRel_zero (z : AN.RiemannSphere)
    {c₁ c₂ : Homology 2 AN.RiemannSphere}
    (h : absToRel ({z}ᶜ : Set AN.RiemannSphere) 2 c₁ =
      absToRel ({z}ᶜ : Set AN.RiemannSphere) 2 c₂) :
    c₁ = c₂ := by
  obtain ⟨_, _, hDet⟩ := ClassCollapseSurface.Basic.proved AN.riemannSphereSurface
  haveI : PreconnectedSpace AN.riemannSphereSurface.carrier := riemannSphere_connected
  have hsub : c₁ - c₂ = 0 := by
    refine hDet {z} (fun x => ⟨z, Set.mem_singleton z, ?_⟩) (c₁ - c₂) ?_
    · exact isPreconnected_univ.subset_connectedComponent (Set.mem_univ x) (Set.mem_univ z)
    · rintro p rfl
      rw [map_sub]
      exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp hsub

/-! ### `sphereParam` as the fundamental cycle of `AN.RiemannSphere` -/

private def sphereQ0 (w : stdSimplex ℝ (Fin 3)) : ℝ := (stdToFloer2 w).val 0 - 1 / 3
private def sphereQ1 (w : stdSimplex ℝ (Fin 3)) : ℝ := (stdToFloer2 w).val 1 - 2 / 3
private def sphereL (w : stdSimplex ℝ (Fin 3)) : ℝ :=
  max (-3 * sphereQ0 w) (max (3 * sphereQ1 w) (3 * (sphereQ0 w - sphereQ1 w)))

private lemma sphereQ0_eq (w : stdSimplex ℝ (Fin 3)) : sphereQ0 w = w.1 2 - 1 / 3 := rfl
private lemma sphereQ1_eq (w : stdSimplex ℝ (Fin 3)) : sphereQ1 w = w.1 1 + w.1 2 - 2 / 3 := rfl

private lemma sphereL_eq (w : stdSimplex ℝ (Fin 3)) :
    sphereL w = max (1 - 3 * w.1 2) (max (1 - 3 * w.1 0) (1 - 3 * w.1 1)) := by
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
    have := w.2.2; rw [Fin.sum_univ_three] at this; exact this
  unfold sphereL
  rw [sphereQ0_eq, sphereQ1_eq]
  congr 1
  · linarith only []
  · congr 1
    · linarith only [hsum]
    · linarith only [hsum]

private lemma sphereL_bounds (w : stdSimplex ℝ (Fin 3)) : 0 ≤ sphereL w ∧ sphereL w ≤ 1 := by
  have h0 : 0 ≤ w.1 0 := w.2.1 0
  have h1 : 0 ≤ w.1 1 := w.2.1 1
  have h2 : 0 ≤ w.1 2 := w.2.1 2
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
    have := w.2.2; rw [Fin.sum_univ_three] at this; exact this
  rw [sphereL_eq]
  constructor
  · by_cases ha : w.1 2 ≤ 1 / 3
    · exact le_trans (by linarith only [ha]) (le_max_left _ _)
    · by_cases hb : w.1 0 ≤ 1 / 3
      · exact le_trans (by linarith only [hb]) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (by linarith only [ha, hb, hsum])
          (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact max_le (by linarith only [h2]) (max_le (by linarith only [h0]) (by linarith only [h1]))

private lemma sphereL_eq_one_of_face (w : stdSimplex ℝ (Fin 3)) (k : Fin 3) (hk : w.1 k = 0) :
    sphereL w = 1 := by
  refine le_antisymm (sphereL_bounds w).2 ?_
  rw [sphereL_eq]
  fin_cases k
  · have h0 : w.1 0 = 0 := hk
    exact le_trans (by linarith only [h0]) (le_trans (le_max_left _ _) (le_max_right _ _))
  · have h1 : w.1 1 = 0 := hk
    exact le_trans (by linarith only [h1]) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have h2 : w.1 2 = 0 := hk
    exact le_trans (by linarith only [h2]) (le_max_left _ _)

private lemma norm_sphereNum_ge {w : stdSimplex ℝ (Fin 3)} (hl : 1 / 2 ≤ sphereL w) :
    (1 / 12 : ℝ) ≤ ‖(sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I‖ := by
  have hre : ((sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I).re = sphereQ1 w := by simp
  have him : ((sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I).im = sphereQ0 w := by simp
  have h1 : |sphereQ1 w| ≤ ‖(sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I‖ := by
    rw [Complex.norm_eq_abs]
    simpa only [hre] using Complex.abs_re_le_abs ((sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I)
  have h2 : |sphereQ0 w| ≤ ‖(sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I‖ := by
    rw [Complex.norm_eq_abs]
    simpa only [him] using Complex.abs_im_le_abs ((sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I)
  unfold sphereL at hl
  rcases le_max_iff.mp hl with ha | hbc
  · have hq0 : sphereQ0 w ≤ -1 / 6 := by linarith only [ha]
    have habs : (1 / 6 : ℝ) ≤ |sphereQ0 w| := by
      rw [abs_of_nonpos (by linarith only [hq0])]; linarith only [hq0]
    linarith only [h2, habs]
  · rcases le_max_iff.mp hbc with hb | hc
    · have hq1 : 1 / 6 ≤ sphereQ1 w := by linarith only [hb]
      have habs : (1 / 6 : ℝ) ≤ |sphereQ1 w| := by
        rw [abs_of_nonneg (by linarith only [hq1])]; linarith only [hq1]
      linarith only [h1, habs]
    · have hdiff : 1 / 6 ≤ sphereQ0 w - sphereQ1 w := by linarith only [hc]
      have hsum : (1 / 6 : ℝ) ≤ |sphereQ0 w| + |sphereQ1 w| := by
        have ht : |sphereQ0 w - sphereQ1 w| ≤ |sphereQ0 w| + |sphereQ1 w| := abs_sub _ _
        have ha' : 1 / 6 ≤ |sphereQ0 w - sphereQ1 w| := le_trans hdiff (le_abs_self _)
        linarith only [ht, ha']
      linarith only [h1, h2, hsum]

private def sphereHomotopyFun (q : unitInterval × stdSimplex ℝ (Fin 3)) : AN.RiemannSphere :=
  if (q.1 : ℝ) * sphereL q.2 < 1 then
    OnePoint.some (((sphereQ1 q.2 : ℂ) + (sphereQ0 q.2 : ℂ) * Complex.I) /
      ((1 - (q.1 : ℝ) * sphereL q.2 : ℝ) : ℂ))
  else
    OnePoint.infty

private lemma continuous_sphereQ0 : Continuous sphereQ0 :=
  ((continuous_apply 2).comp continuous_subtype_val).sub continuous_const

private lemma continuous_sphereQ1 : Continuous sphereQ1 :=
  (((continuous_apply 1).comp continuous_subtype_val).add
    ((continuous_apply 2).comp continuous_subtype_val)).sub continuous_const

private lemma continuous_sphereL : Continuous sphereL :=
  (continuous_const.mul continuous_sphereQ0).max
    ((continuous_const.mul continuous_sphereQ1).max
      (continuous_const.mul (continuous_sphereQ0.sub continuous_sphereQ1)))

private lemma continuous_sphereHomotopyFun : Continuous sphereHomotopyFun := by
  rw [continuous_iff_continuousAt]
  intro q
  have hprod : Continuous (fun p : unitInterval × stdSimplex ℝ (Fin 3) => (p.1 : ℝ) * sphereL p.2) :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_sphereL.comp continuous_snd)
  by_cases hlt : (q.1 : ℝ) * sphereL q.2 < 1
  · have hopen : IsOpen {p : unitInterval × stdSimplex ℝ (Fin 3) | (p.1 : ℝ) * sphereL p.2 < 1} :=
      isOpen_Iio.preimage hprod
    have hnum : Continuous (fun p : unitInterval × stdSimplex ℝ (Fin 3) =>
        (sphereQ1 p.2 : ℂ) + (sphereQ0 p.2 : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (continuous_sphereQ1.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp (continuous_sphereQ0.comp continuous_snd)).mul
          continuous_const)
    have hden : Continuous (fun p : unitInterval × stdSimplex ℝ (Fin 3) =>
        ((1 - (p.1 : ℝ) * sphereL p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub hprod)
    have hne : ((1 - (q.1 : ℝ) * sphereL q.2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne'
    have hcont : ContinuousAt (fun p : unitInterval × stdSimplex ℝ (Fin 3) =>
        OnePoint.some (((sphereQ1 p.2 : ℂ) + (sphereQ0 p.2 : ℂ) * Complex.I) /
          ((1 - (p.1 : ℝ) * sphereL p.2 : ℝ) : ℂ))) q :=
      OnePoint.continuous_coe.continuousAt.comp (hnum.continuousAt.div hden.continuousAt hne)
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds hlt] with p hp
    simp only [sphereHomotopyFun, if_pos hp]
  · push_neg at hlt
    have hval : sphereHomotopyFun q = OnePoint.infty := by
      simp only [sphereHomotopyFun, if_neg (not_lt.mpr hlt)]
    rw [ContinuousAt, hval, OnePoint.nhds_infty_eq]
    intro U hU
    rw [Filter.mem_sup, Filter.mem_map, coclosedCompact_eq_cocompact, Filter.mem_cocompact] at hU
    obtain ⟨⟨K, hK, hKs⟩, hUinf⟩ := hU
    rw [Filter.mem_map]
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    let M : ℝ := max R 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let δ : ℝ := min (1 / 2) (1 / (24 * M))
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hopen : IsOpen {p : unitInterval × stdSimplex ℝ (Fin 3) | 1 - δ < (p.1 : ℝ) * sphereL p.2} :=
      isOpen_Ioi.preimage hprod
    have hmem_q : 1 - δ < (q.1 : ℝ) * sphereL q.2 := by linarith only [hlt, hδpos]
    filter_upwards [hopen.mem_nhds hmem_q] with p hp
    by_cases hplt : (p.1 : ℝ) * sphereL p.2 < 1
    · have hhalf : 1 / 2 < (p.1 : ℝ) * sphereL p.2 := by
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        linarith only [hp, hδ1]
      have hlhalf : 1 / 2 ≤ sphereL p.2 := by
        have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        have hl0 : 0 ≤ sphereL p.2 := (sphereL_bounds p.2).1
        have hmul : (p.1 : ℝ) * sphereL p.2 ≤ sphereL p.2 := mul_le_of_le_one_left hl0 hs1
        linarith only [hhalf, hmul]
      have hnum_ge := norm_sphereNum_ge hlhalf
      have hden_pos : 0 < 1 - (p.1 : ℝ) * sphereL p.2 := sub_pos.mpr hplt
      have hden_lt : 1 - (p.1 : ℝ) * sphereL p.2 < 1 / (24 * M) := by
        have hδ2 : δ ≤ 1 / (24 * M) := min_le_right _ _
        linarith only [hp, hδ2]
      set z : ℂ := ((sphereQ1 p.2 : ℂ) + (sphereQ0 p.2 : ℂ) * Complex.I) /
        ((1 - (p.1 : ℝ) * sphereL p.2 : ℝ) : ℂ)
      have hnorm : M < ‖z‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
        rw [lt_div_iff₀ hden_pos]
        have h1 : M * (1 - (p.1 : ℝ) * sphereL p.2) < M * (1 / (24 * M)) :=
          mul_lt_mul_of_pos_left hden_lt hMpos
        have h2 : M * (1 / (24 * M)) = 1 / 24 := by
          rw [mul_one_div, mul_comm (24 : ℝ) M, div_mul_eq_div_div, div_self hMpos.ne']
        linarith only [h1, h2, hnum_ge]
      have hzK : z ∉ K := by
        intro hz
        have hle := hR z hz
        have hRM : R ≤ M := le_max_left R 1
        linarith only [hnorm, hle, hRM]
      have hval_p : sphereHomotopyFun p = OnePoint.some z := by
        simp only [sphereHomotopyFun, if_pos hplt, z]
      change sphereHomotopyFun p ∈ U
      rw [hval_p]
      exact hKs hzK
    · have hval_p : sphereHomotopyFun p = OnePoint.infty := by
        simp only [sphereHomotopyFun, if_neg hplt]
      change sphereHomotopyFun p ∈ U
      rw [hval_p]
      exact hUinf

private def sphereHomotopy : C(unitInterval × stdSimplex ℝ (Fin 3), AN.RiemannSphere) :=
  ⟨sphereHomotopyFun, continuous_sphereHomotopyFun⟩

/-- Continuous `2`-simplex `AN.sphereParam ∘ stdToFloer2` on `AN.RiemannSphere`. -/
def sphereParamSimplex : Simplex 2 AN.RiemannSphere where
  toFun w := AN.sphereParam (stdToFloer2 w)
  continuous_toFun := by
    have heq : (fun w : stdSimplex ℝ (Fin 3) => AN.sphereParam (stdToFloer2 w)) =
        fun w => sphereHomotopy (1, w) := by
      funext w
      change AN.sphereParam (stdToFloer2 w) = sphereHomotopyFun (1, w)
      unfold AN.sphereParam sphereHomotopyFun sphereL sphereQ0 sphereQ1
      simp only [Set.Icc.coe_one, one_mul]
    rw [heq]
    exact sphereHomotopy.continuous.comp (continuous_const.prod_mk continuous_id)

theorem continuous_sphereParam : Continuous AN.sphereParam := by
  have heq : AN.sphereParam = sphereParamSimplex ∘ stdToFloer2.symm := by
    funext p
    change AN.sphereParam p = AN.sphereParam (stdToFloer2 (stdToFloer2.symm p))
    rw [Homeomorph.apply_symm_apply]
  rw [heq]
  exact sphereParamSimplex.continuous.comp stdToFloer2.symm.continuous

private def constInftySimplex (n : ℕ) : Simplex n AN.RiemannSphere :=
  ContinuousMap.const _ OnePoint.infty

/-- The explicit `2`-cycle `sphereParamSimplex - constInftySimplex 2` on `AN.RiemannSphere`. -/
def sphereParamCycle : Chain 2 AN.RiemannSphere :=
  Finsupp.single sphereParamSimplex 1 - Finsupp.single (constInftySimplex 2) 1

private theorem sphereParamSimplex_face (i : Fin 3) :
    sphereParamSimplex.comp (faceMap 1 i) = constInftySimplex 1 := by
  refine ContinuousMap.ext fun p => ?_
  have hk : (faceMap 1 i p).1 i = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 p.1
  have hl : sphereL (faceMap 1 i p) = 1 := sphereL_eq_one_of_face (faceMap 1 i p) i hk
  change AN.sphereParam (stdToFloer2 (faceMap 1 i p)) = OnePoint.infty
  unfold AN.sphereParam
  change (if sphereL (faceMap 1 i p) < 1 then _ else OnePoint.infty) = OnePoint.infty
  rw [hl, if_neg (lt_irrefl 1)]

theorem sphereParamCycle_mem_cycles :
    sphereParamCycle ∈ relCycles (∅ : Set AN.RiemannSphere) 2 := by
  have hbd : boundary 2 sphereParamCycle = 0 := by
    change boundaryPos 1 sphereParamCycle = 0
    unfold sphereParamCycle
    rw [map_sub, boundaryPos_single, boundaryPos_single]
    have h1 : ∀ i : Fin 3, sphereParamSimplex.comp (faceMap 1 i) =
        (constInftySimplex 2).comp (faceMap 1 i) := fun i => sphereParamSimplex_face i
    simp_rw [h1]
    exact sub_self _
  change boundary 2 sphereParamCycle ∈ relChains (∅ : Set AN.RiemannSphere) 1
  rw [hbd]
  exact Submodule.zero_mem _

/-- The explicit fundamental homology class of `AN.RiemannSphere`. -/
def sphereFundClass : Homology 2 AN.RiemannSphere :=
  relClass sphereParamCycle sphereParamCycle_mem_cycles

theorem chainToFloer_push_sphereParamCycle {X : Type} [TopologicalSpace X]
    (f : C(AN.RiemannSphere, X)) :
    chainToFloer (pushChain f 2 sphereParamCycle) = AN.sphereChain f := by
  unfold sphereParamCycle AN.sphereChain
  rw [map_sub, pushChain_single, pushChain_single, map_sub, chainToFloer_single_one,
    chainToFloer_single_one]
  congr 1
  · congr 1
    funext p
    change f (AN.sphereParam (stdToFloer2 (stdToFloer2.symm p))) = f (AN.sphereParam p)
    rw [Homeomorph.apply_symm_apply]

private lemma mem_convexHull_triple {a b c : ℂ} {w0 w1 w2 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w0 + w1 + w2 = 1) :
    w0 • a + w1 • b + w2 • c ∈ convexHull ℝ ({a, b, c} : Set ℂ) := by
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set ℂ) := subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({a, b, c} : Set ℂ)
  by_cases h01 : w0 + w1 = 0
  · have h0 : w0 = 0 := by linarith only [hw0, hw1, h01]
    have h1 : w1 = 0 := by linarith only [hw0, hw1, h01]
    have h2 : w2 = 1 := by linarith only [hsum, h01]
    rw [h0, h1, h2, zero_smul, zero_smul, add_zero, zero_add, one_smul]
    exact hc
  · have hpos : 0 < w0 + w1 := lt_of_le_of_ne (add_nonneg hw0 hw1) (Ne.symm h01)
    have hab : (w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b ∈ convexHull ℝ ({a, b, c} : Set ℂ) :=
      hconv ha hb (div_nonneg hw0 hpos.le) (div_nonneg hw1 hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
    have hall := hconv hab hc hpos.le hw2 hsum
    have heq : (w0 + w1) • ((w0 / (w0 + w1)) • a + (w1 / (w0 + w1)) • b) + w2 • c =
        w0 • a + w1 • b + w2 • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rwa [heq] at hall

theorem isFundamentalClass_sphereFundClass :
    AN.IsFundamentalClass AN.riemannSphereSurface sphereFundClass := by
  obtain ⟨c₀, hc₀⟩ := (ClassCollapseSurface.Basic.proved AN.riemannSphereSurface).1
  suffices hEq : sphereFundClass = c₀ by rw [hEq]; exact hc₀
  refine riemannSphere_eq_of_absToRel_zero (OnePoint.some 0) ?_
  have hLoc := (ClassCollapseSurface.Basic.proved AN.riemannSphereSurface).2.1 (OnePoint.some 0)
  refine hLoc ?_ (hc₀ (OnePoint.some 0))
  -- Show `absToRel ({0}ᶜ) 2 sphereFundClass ∈ localOrientationClasses _ (OnePoint.some 0)`
  let z0 : AN.RiemannSphere := OnePoint.some 0
  have hA_hom : ∀ (s : unitInterval) (w : stdSimplex ℝ (Fin 3)) (k : Fin 3),
      w.1 k = 0 → sphereHomotopy (s, w) ∈ ({z0}ᶜ : Set AN.RiemannSphere) := by
    intro s w k hk hz
    rw [Set.mem_singleton_iff] at hz
    have hl : sphereL w = 1 := sphereL_eq_one_of_face w k hk
    change sphereHomotopyFun (s, w) = OnePoint.some 0 at hz
    unfold sphereHomotopyFun at hz
    split_ifs at hz with hlt
    · have hnum : (1 / 12 : ℝ) ≤ ‖(sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I‖ :=
        norm_sphereNum_ge (by linarith only [hl])
      have hdiv0 := Option.some.inj hz
      have hden : ((1 - (s : ℝ) * sphereL w : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_pos.mpr hlt).ne'
      have hnum0 : (sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right hden
      rw [hnum0, norm_zero] at hnum
      linarith only [hnum]
    · exact OnePoint.infty_ne_coe 0 hz
  let a : ℂ := (-2 / 3 : ℝ) + (-1 / 3 : ℝ) * Complex.I
  let b : ℂ := (1 / 3 : ℝ) + (-1 / 3 : ℝ) * Complex.I
  let c : ℂ := (1 / 3 : ℝ) + (2 / 3 : ℝ) * Complex.I
  have htri_eq : ∀ w : stdSimplex ℝ (Fin 3),
      AN.triangleMap a b c w = (sphereQ1 w : ℂ) + (sphereQ0 w : ℂ) * Complex.I := by
    intro w
    have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by
      have := w.2.2; rw [Fin.sum_univ_three] at this; exact this
    unfold AN.triangleMap
    rw [sphereQ0_eq, sphereQ1_eq]
    apply Complex.ext
    · simp only [a, b, c, Complex.add_re, Complex.mul_re, Complex.real_smul, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero]
      linarith only [hsum]
    · simp only [a, b, c, Complex.add_im, Complex.mul_im, Complex.real_smul, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one, zero_add]
      linarith only [hsum]
  let σ₀ : Simplex 2 AN.RiemannSphere :=
    ⟨fun w => OnePoint.some (AN.triangleMap a b c w),
      OnePoint.continuous_coe.comp (ClassBiholo.continuous_triangleMap a b c)⟩
  have h0_eq : ∀ w, σ₀ w = sphereHomotopy (0, w) := by
    intro w
    change OnePoint.some (AN.triangleMap a b c w) = sphereHomotopyFun (0, w)
    unfold sphereHomotopyFun
    simp only [Set.Icc.coe_zero, zero_mul, zero_lt_one, ↓reduceIte, sub_zero, Complex.ofReal_one,
      div_one, htri_eq]
  have h1_eq : ∀ w, sphereParamSimplex w = sphereHomotopy (1, w) := by
    intro w
    change AN.sphereParam (stdToFloer2 w) = sphereHomotopyFun (1, w)
    unfold AN.sphereParam sphereHomotopyFun sphereL sphereQ0 sphereQ1
    simp only [Set.Icc.coe_one, one_mul]
  have hc0_rel : Finsupp.single σ₀ (1 : ℤ) ∈ relCycles ({z0}ᶜ : Set AN.RiemannSphere) 2 :=
    ClassBiholo.mem_relCycles_of_boundary σ₀ fun w k hk => by rw [h0_eq w]; exact hA_hom 0 w k hk
  have hc1_rel : Finsupp.single sphereParamSimplex (1 : ℤ) ∈
      relCycles ({z0}ᶜ : Set AN.RiemannSphere) 2 :=
    ClassBiholo.mem_relCycles_of_boundary sphereParamSimplex fun w k hk => by
      rw [h1_eq w]; exact hA_hom 1 w k hk
  have hinf_mem : Finsupp.single (constInftySimplex 2) (1 : ℤ) ∈
      relChains ({z0}ᶜ : Set AN.RiemannSphere) 2 := by
    refine Finsupp.single_mem_supported ℤ _ ?_
    rintro _ ⟨_, rfl⟩
    exact OnePoint.infty_ne_coe 0
  have hcycle_rel : sphereParamCycle ∈ relCycles ({z0}ᶜ : Set AN.RiemannSphere) 2 := by
    have hbd : boundary 2 sphereParamCycle = 0 := by
      change boundaryPos 1 sphereParamCycle = 0
      unfold sphereParamCycle
      rw [map_sub, boundaryPos_single, boundaryPos_single]
      have h1 : ∀ i : Fin 3, sphereParamSimplex.comp (faceMap 1 i) =
          (constInftySimplex 2).comp (faceMap 1 i) := fun i => sphereParamSimplex_face i
      simp_rw [h1]
      exact sub_self _
    change boundary 2 sphereParamCycle ∈ relChains ({z0}ᶜ : Set AN.RiemannSphere) 1
    rw [hbd]; exact Submodule.zero_mem _
  have hrel_eq : absToRel ({z0}ᶜ : Set AN.RiemannSphere) 2 sphereFundClass =
      relClass (Finsupp.single σ₀ 1) hc0_rel := by
    rw [sphereFundClass, absToRel_class ({z0}ᶜ) 2 sphereParamCycle_mem_cycles hcycle_rel]
    have h1 : relClass sphereParamCycle hcycle_rel =
        relClass (Finsupp.single sphereParamSimplex 1) hc1_rel := by
      refine (Submodule.Quotient.eq _).2 ?_
      change sphereParamCycle - Finsupp.single sphereParamSimplex 1 ∈
        relBoundaries ({z0}ᶜ : Set AN.RiemannSphere) 2
      have hsub : sphereParamCycle - Finsupp.single sphereParamSimplex 1 =
          -Finsupp.single (constInftySimplex 2) 1 := by
        unfold sphereParamCycle; abel
      rw [hsub]
      exact Submodule.mem_sup_right (Submodule.neg_mem _ hinf_mem)
    rw [h1]
    exact (ClassBiholo.class_eq_of_homotopy sphereHomotopy hA_hom σ₀ sphereParamSimplex
      h0_eq h1_eq hc0_rel hc1_rel).symm
  have hchart0 : chartAt ℂ z0 = AN.RiemannSphere.chart0 := by
    show (if z0 = OnePoint.infty then AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
    rw [if_neg (OnePoint.coe_ne_infty 0)]
  have hpos : AN.IsPositiveTriangle a b c := by
    unfold AN.IsPositiveTriangle
    have hba : b - a = 1 := by
      apply Complex.ext
      · simp [a, b]; norm_num
      · simp [a, b]
    have hca : c - a = 1 + Complex.I := by
      apply Complex.ext
      · simp [a, c]; norm_num
      · simp [a, c]; norm_num
    rw [hba, hca, map_one, one_mul]
    simp
  have hint : chartAt ℂ z0 z0 ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) := by
    have hcz : chartAt ℂ z0 z0 = 0 := by rw [hchart0]; rfl
    rw [hcz]
    have hball : Metric.ball (0 : ℂ) (1 / 6) ⊆ convexHull ℝ ({a, b, c} : Set ℂ) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_eq_abs] at hz
      have hre : |z.re| < 1 / 6 := lt_of_le_of_lt (Complex.abs_re_le_abs z) hz
      have him : |z.im| < 1 / 6 := lt_of_le_of_lt (Complex.abs_im_le_abs z) hz
      have hre1 : -(1 / 6) < z.re ∧ z.re < 1 / 6 := abs_lt.mp hre
      have him1 : -(1 / 6) < z.im ∧ z.im < 1 / 6 := abs_lt.mp him
      let w0 : ℝ := 1 / 3 - z.re
      let w1 : ℝ := 1 / 3 + z.re - z.im
      let w2 : ℝ := 1 / 3 + z.im
      have hw0 : 0 ≤ w0 := by dsimp only [w0]; linarith only [hre1.2]
      have hw1 : 0 ≤ w1 := by dsimp only [w1]; linarith only [hre1.1, him1.2]
      have hw2 : 0 ≤ w2 := by dsimp only [w2]; linarith only [him1.1]
      have hwsum : w0 + w1 + w2 = 1 := by ring
      have hz_eq : z = w0 • a + w1 • b + w2 • c := by
        apply Complex.ext
        · simp only [a, b, c, w0, w1, w2, Complex.add_re, Complex.mul_re, Complex.real_smul,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
            mul_one, add_zero]
          ring
        · simp only [a, b, c, w0, w1, w2, Complex.add_im, Complex.mul_im, Complex.real_smul,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
            mul_one, zero_add]
          ring
      rw [hz_eq]
      exact mem_convexHull_triple hw0 hw1 hw2 hwsum
    exact mem_interior.mpr ⟨Metric.ball 0 (1 / 6), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
  refine ⟨σ₀, a, b, c, hc0_rel, hpos, hint, ?_, ?_, hrel_eq⟩
  · intro p; rw [hchart0]; trivial
  · intro p; rw [hchart0]; rfl

/-! ### Bottom disk + middle annulus + top disk decomposition of `AN.RiemannSphere` -/

/-- Bottom disk embedding `CappingDisk → AN.RiemannSphere`, `w ↦ OnePoint.some (e⁻¹ · w)`. -/
def botMap : C(CappingDisk, AN.RiemannSphere) where
  toFun w := OnePoint.some ((Real.exp (-1) : ℂ) * w.val)
  continuous_toFun := OnePoint.continuous_coe.comp (continuous_const.mul continuous_subtype_val)

/-- Top disk embedding `CappingDisk → AN.RiemannSphere`, `w ↦ inv (OnePoint.some (e⁻¹ · conj w))`. -/
def topMap : C(CappingDisk, AN.RiemannSphere) where
  toFun w := AN.RiemannSphere.inv (OnePoint.some ((Real.exp (-1) : ℂ) * (starRingEnd ℂ) w.val))
  continuous_toFun := AN.RiemannSphere.continuous_inv.comp
    (OnePoint.continuous_coe.comp
      (continuous_const.mul (Complex.continuous_conj.comp continuous_subtype_val)))

/-- Middle annulus map `(t, ρ) ↦ OnePoint.some (exp (ρ + i t))`. -/
def annMap (q : ℝ × ℝ) : AN.RiemannSphere :=
  OnePoint.some (Complex.exp ((q.2 : ℂ) + (q.1 : ℂ) * Complex.I))

theorem continuous_annMap : Continuous annMap :=
  OnePoint.continuous_coe.comp
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))

theorem botMap_boundary (t : ℝ) :
    botMap (boundaryPoint (turn ((t : ℝ) : AN.FloerTime))) = annMap (2 * Real.pi * t, -1) := by
  change OnePoint.some ((Real.exp (-1) : ℂ) * (turn (t : AN.FloerTime)).val) =
    OnePoint.some (Complex.exp (((-1 : ℝ) : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
  congr 1
  rw [turn_real]
  change (Real.exp (-1) : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) = _
  rw [Circle.coe_exp, Complex.exp_add, Complex.ofReal_exp]

theorem topMap_boundary (t : ℝ) :
    topMap (boundaryPoint (turn ((t : ℝ) : AN.FloerTime))) = annMap (2 * Real.pi * t, 1) := by
  change AN.RiemannSphere.inv
      (OnePoint.some ((Real.exp (-1) : ℂ) * (starRingEnd ℂ) (turn (t : AN.FloerTime)).val)) =
    OnePoint.some (Complex.exp (((1 : ℝ) : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I))
  rw [turn_real]
  have hval : (Real.exp (-1) : ℂ) * (starRingEnd ℂ) (circleModel (Circle.exp (2 * Real.pi * t))).val =
      Complex.exp (((-1 : ℝ) : ℂ) - ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    change (Real.exp (-1) : ℂ) * (starRingEnd ℂ) (Circle.exp (2 * Real.pi * t) : ℂ) = _
    rw [Circle.coe_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.ofReal_exp, ← Complex.exp_add, sub_eq_add_neg]
  rw [hval, AN.RiemannSphere.inv_coe, if_neg (Complex.exp_ne_zero _), ← Complex.exp_neg]
  congr 2
  push_cast
  ring

theorem annMap_add_two_pi (t ρ : ℝ) : annMap (t + 2 * Real.pi, ρ) = annMap (t, ρ) := by
  unfold annMap
  congr 1
  have h : ((ρ : ℂ) + ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      ((ρ : ℂ) + (t : ℂ) * Complex.I) + (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Standard `2`-simplex `U ∘ affinePoint a b c ∘ stdToFloer2` for a continuous `U : ℝ × ℝ → X`. -/
def stdTriSimplex {X : Type} [TopologicalSpace X] (U : C(ℝ × ℝ, X)) (a b c : ℝ × ℝ) :
    Simplex 2 X where
  toFun w := U (AN.affinePoint a b c (stdToFloer2 w))
  continuous_toFun := by
    have haff : Continuous (fun w : stdSimplex ℝ (Fin 3) =>
        AN.affinePoint a b c (stdToFloer2 w)) := by
      unfold AN.affinePoint
      have hc0 : Continuous (fun w : stdSimplex ℝ (Fin 3) => (stdToFloer2 w).val 0) :=
        (continuous_apply 0).comp (continuous_subtype_val.comp stdToFloer2.continuous)
      have hc1 : Continuous (fun w : stdSimplex ℝ (Fin 3) => (stdToFloer2 w).val 1) :=
        (continuous_apply 1).comp (continuous_subtype_val.comp stdToFloer2.continuous)
      refine Continuous.prod_mk ?_ ?_
      · exact (((continuous_const.sub hc1).mul continuous_const).add
          ((hc1.sub hc0).mul continuous_const)).add (hc0.mul continuous_const)
      · exact (((continuous_const.sub hc1).mul continuous_const).add
          ((hc1.sub hc0).mul continuous_const)).add (hc0.mul continuous_const)
    exact U.continuous.comp haff

/-- Singular `2`-chain lifting `AN.annulusChain` to `SingHom.Chain 2 X`. -/
def stdAnnulusChain {X : Type} [TopologicalSpace X] (U : C(ℝ × ℝ, X)) : Chain 2 X :=
  let t₁ := 2 * Real.pi / 3
  let t₂ := 4 * Real.pi / 3
  let t₃ := 2 * Real.pi
  Finsupp.single (stdTriSimplex U (0, -1) (t₁, -1) (0, 1)) (AN.orientSign (0, -1) (t₁, -1) (0, 1)) +
  Finsupp.single (stdTriSimplex U (t₁, -1) (0, 1) (t₁, 1)) (AN.orientSign (t₁, -1) (0, 1) (t₁, 1)) +
  Finsupp.single (stdTriSimplex U (t₁, -1) (t₂, -1) (t₁, 1)) (AN.orientSign (t₁, -1) (t₂, -1) (t₁, 1)) +
  Finsupp.single (stdTriSimplex U (t₂, -1) (t₁, 1) (t₂, 1)) (AN.orientSign (t₂, -1) (t₁, 1) (t₂, 1)) +
  Finsupp.single (stdTriSimplex U (t₃, -1) (t₂, -1) (t₂, 1)) (AN.orientSign (t₃, -1) (t₂, -1) (t₂, 1)) +
  Finsupp.single (stdTriSimplex U (t₃, -1) (t₃, 1) (t₂, 1)) (AN.orientSign (t₃, -1) (t₃, 1) (t₂, 1))

theorem chainToFloer_stdAnnulusChain {X : Type} [TopologicalSpace X] (U : C(ℝ × ℝ, X)) :
    chainToFloer (stdAnnulusChain U) = AN.annulusChain U := by
  have hterm : ∀ a b c : ℝ × ℝ,
      chainToFloer (Finsupp.single (stdTriSimplex U a b c) (AN.orientSign a b c)) =
        AN.triTerm U a b c := fun a b c => by
    rw [chainToFloer_single]
    unfold AN.triTerm
    congr 2
    funext p
    change U (AN.affinePoint a b c (stdToFloer2 (stdToFloer2.symm p))) = U (AN.affinePoint a b c p)
    rw [Homeomorph.apply_symm_apply]
  unfold stdAnnulusChain AN.annulusChain
  simp only [map_add, hterm]

theorem pushChain_stdAnnulusChain {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : C(ℝ × ℝ, X)) :
    pushChain f 2 (stdAnnulusChain U) = stdAnnulusChain (f.comp U) := by
  have hterm : ∀ a b c : ℝ × ℝ,
      f.comp (stdTriSimplex U a b c) = stdTriSimplex (f.comp U) a b c := fun a b c => by
    refine ContinuousMap.ext fun w => rfl
  unfold stdAnnulusChain
  simp only [map_add, pushChain_single, hterm]

private def stdEdge {X : Type} [TopologicalSpace X] (U : C(ℝ × ℝ, X)) (a b : ℝ × ℝ) :
    Simplex 1 X where
  toFun p := U (p.1 0 * a.1 + p.1 1 * b.1, p.1 0 * a.2 + p.1 1 * b.2)
  continuous_toFun := U.continuous.comp
    ((((continuous_apply 0).comp continuous_subtype_val).mul continuous_const |>.add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)).prod_mk
    (((continuous_apply 0).comp continuous_subtype_val).mul continuous_const |>.add
      (((continuous_apply 1).comp continuous_subtype_val).mul continuous_const)))

private lemma stdTriSimplex_faces {X : Type} [TopologicalSpace X]
    (U : C(ℝ × ℝ, X)) (a b c : ℝ × ℝ) :
    (stdTriSimplex U a b c).comp (faceMap 1 0) = stdEdge U b c ∧
    (stdTriSimplex U a b c).comp (faceMap 1 1) = stdEdge U a c ∧
    (stdTriSimplex U a b c).comp (faceMap 1 2) = stdEdge U a b := by
  have hsum : ∀ p : stdSimplex ℝ (Fin 2), p.1 0 + p.1 1 = 1 := fun p => by
    have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
  refine ⟨ContinuousMap.ext fun p => ?_, ContinuousMap.ext fun p => ?_,
      ContinuousMap.ext fun p => ?_⟩
  · change U (AN.affinePoint a b c (stdToFloer2 (faceMap 1 0 p))) =
      U (p.1 0 * b.1 + p.1 1 * c.1, p.1 0 * b.2 + p.1 1 * c.2)
    congr 1
    have hs : p.1 0 + p.1 1 = 1 := hsum p
    have h10 : 1 - p.1 1 = p.1 0 := by linarith only [hs]
    change ((1 - (p.1 0 + p.1 1)) * a.1 + (p.1 0 + p.1 1 - p.1 1) * b.1 + p.1 1 * c.1,
        (1 - (p.1 0 + p.1 1)) * a.2 + (p.1 0 + p.1 1 - p.1 1) * b.2 + p.1 1 * c.2) = _
    exact Prod.ext (by rw [hs, h10]; ring) (by rw [hs, h10]; ring)
  · change U (AN.affinePoint a b c (stdToFloer2 (faceMap 1 1 p))) =
      U (p.1 0 * a.1 + p.1 1 * c.1, p.1 0 * a.2 + p.1 1 * c.2)
    congr 1
    have hs : p.1 0 + p.1 1 = 1 := hsum p
    have h0 : 1 - (0 + p.1 1) = p.1 0 := by linarith only [hs]
    change ((1 - (0 + p.1 1)) * a.1 + (0 + p.1 1 - p.1 1) * b.1 + p.1 1 * c.1,
        (1 - (0 + p.1 1)) * a.2 + (0 + p.1 1 - p.1 1) * b.2 + p.1 1 * c.2) = _
    exact Prod.ext (by rw [h0]; ring) (by rw [h0]; ring)
  · change U (AN.affinePoint a b c (stdToFloer2 (faceMap 1 2 p))) =
      U (p.1 0 * a.1 + p.1 1 * b.1, p.1 0 * a.2 + p.1 1 * b.2)
    congr 1
    have hs : p.1 0 + p.1 1 = 1 := hsum p
    have h0 : 1 - (p.1 1 + 0) = p.1 0 := by linarith only [hs]
    change ((1 - (p.1 1 + 0)) * a.1 + (p.1 1 + 0 - 0) * b.1 + 0 * c.1,
        (1 - (p.1 1 + 0)) * a.2 + (p.1 1 + 0 - 0) * b.2 + 0 * c.2) = _
    exact Prod.ext (by rw [h0]; ring) (by rw [h0]; ring)

private lemma boundary_stdTriSimplex {X : Type} [TopologicalSpace X]
    (U : C(ℝ × ℝ, X)) (a b c : ℝ × ℝ) (m : ℤ) :
    boundary 2 (Finsupp.single (stdTriSimplex U a b c) m) =
      Finsupp.single (stdEdge U b c) m - Finsupp.single (stdEdge U a c) m +
        Finsupp.single (stdEdge U a b) m := by
  change boundaryPos 1 (Finsupp.single (stdTriSimplex U a b c) m) = _
  rw [boundaryPos_single, Fin.sum_univ_three]
  obtain ⟨hf0, hf1, hf2⟩ := stdTriSimplex_faces U a b c
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
    show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg]
  abel

private lemma boundary_stdAnnulusChain_annMap :
    let U : C(ℝ × ℝ, AN.RiemannSphere) := ⟨annMap, continuous_annMap⟩
    let t₁ := 2 * Real.pi / 3
    let t₂ := 4 * Real.pi / 3
    let t₃ := 2 * Real.pi
    boundary 2 (stdAnnulusChain U) =
      (Finsupp.single (stdEdge U (0, 1) (t₁, 1)) 1 +
       Finsupp.single (stdEdge U (t₁, 1) (t₂, 1)) 1 -
       Finsupp.single (stdEdge U (t₃, 1) (t₂, 1)) 1) -
      (Finsupp.single (stdEdge U (0, -1) (t₁, -1)) 1 +
       Finsupp.single (stdEdge U (t₁, -1) (t₂, -1)) 1 -
       Finsupp.single (stdEdge U (t₃, -1) (t₂, -1)) 1) := by
  intro U t₁ t₂ t₃
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := AN.annulus_orientSigns
  unfold stdAnnulusChain
  change boundary 2 (
    Finsupp.single (stdTriSimplex U (0, -1) (t₁, -1) (0, 1))
      (AN.orientSign (0, -1) (t₁, -1) (0, 1)) +
    Finsupp.single (stdTriSimplex U (t₁, -1) (0, 1) (t₁, 1))
      (AN.orientSign (t₁, -1) (0, 1) (t₁, 1)) +
    Finsupp.single (stdTriSimplex U (t₁, -1) (t₂, -1) (t₁, 1))
      (AN.orientSign (t₁, -1) (t₂, -1) (t₁, 1)) +
    Finsupp.single (stdTriSimplex U (t₂, -1) (t₁, 1) (t₂, 1))
      (AN.orientSign (t₂, -1) (t₁, 1) (t₂, 1)) +
    Finsupp.single (stdTriSimplex U (t₃, -1) (t₂, -1) (t₂, 1))
      (AN.orientSign (t₃, -1) (t₂, -1) (t₂, 1)) +
    Finsupp.single (stdTriSimplex U (t₃, -1) (t₃, 1) (t₂, 1))
      (AN.orientSign (t₃, -1) (t₃, 1) (t₂, 1))) = _
  rw [s1, s2, s3, s4, s5, s6]
  have hseam : stdEdge U (t₃, -1) (t₃, 1) = stdEdge U (0, -1) (0, 1) := by
    refine ContinuousMap.ext fun p => ?_
    have hsum : p.1 0 + p.1 1 = 1 := by
      have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
    change annMap (p.1 0 * t₃ + p.1 1 * t₃, _) = annMap (p.1 0 * 0 + p.1 1 * 0, _)
    have ht : p.1 0 * t₃ + p.1 1 * t₃ = (p.1 0 * 0 + p.1 1 * 0) + 2 * Real.pi := by
      dsimp only [t₃]
      calc p.1 0 * (2 * Real.pi) + p.1 1 * (2 * Real.pi)
          = (p.1 0 + p.1 1) * (2 * Real.pi) := by ring
        _ = 1 * (2 * Real.pi) := by rw [hsum]
        _ = (p.1 0 * 0 + p.1 1 * 0) + 2 * Real.pi := by ring
    rw [ht, annMap_add_two_pi]
  have h1 := boundary_stdTriSimplex U (0, -1) (t₁, -1) (0, 1) (-1)
  have h2 := boundary_stdTriSimplex U (t₁, -1) (0, 1) (t₁, 1) 1
  have h3 := boundary_stdTriSimplex U (t₁, -1) (t₂, -1) (t₁, 1) (-1)
  have h4 := boundary_stdTriSimplex U (t₂, -1) (t₁, 1) (t₂, 1) 1
  have h5 := boundary_stdTriSimplex U (t₃, -1) (t₂, -1) (t₂, 1) 1
  have h6 := boundary_stdTriSimplex U (t₃, -1) (t₃, 1) (t₂, 1) (-1)
  rw [hseam] at h6
  simp only [map_add]
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Finsupp.single_neg]
  abel

private lemma chartSimplex_boundary_edges (T : TriangleChart) :
    let U : C(ℝ × ℝ, AN.RiemannSphere) := ⟨annMap, continuous_annMap⟩
    let t₁ := 2 * Real.pi / 3
    let t₂ := 4 * Real.pi / 3
    let t₃ := 2 * Real.pi
    boundary 2 (pushChain botMap 2 (Finsupp.single (chartSimplex T) 1)) =
      Finsupp.single (stdEdge U (0, -1) (t₁, -1)) 1 +
      Finsupp.single (stdEdge U (t₁, -1) (t₂, -1)) 1 -
      Finsupp.single (stdEdge U (t₃, -1) (t₂, -1)) 1 ∧
    boundary 2 (pushChain topMap 2 (Finsupp.single (chartSimplex T) 1)) =
      Finsupp.single (stdEdge U (0, 1) (t₁, 1)) 1 +
      Finsupp.single (stdEdge U (t₁, 1) (t₂, 1)) 1 -
      Finsupp.single (stdEdge U (t₃, 1) (t₂, 1)) 1 := by
  intro U t₁ t₂ t₃
  have hsum : ∀ p : stdSimplex ℝ (Fin 2), p.1 0 + p.1 1 = 1 := fun p => by
    have := p.2.2; rw [Fin.sum_univ_two] at this; exact this
  have hbd : ∀ (f : C(CappingDisk, AN.RiemannSphere)) (ρ : ℝ)
      (hfb : ∀ t : ℝ, f (boundaryPoint (turn (t : AN.FloerTime))) = annMap (2 * Real.pi * t, ρ)),
      boundary 2 (pushChain f 2 (Finsupp.single (chartSimplex T) 1)) =
        Finsupp.single (stdEdge U (0, ρ) (t₁, ρ)) 1 +
        Finsupp.single (stdEdge U (t₁, ρ) (t₂, ρ)) 1 -
        Finsupp.single (stdEdge U (t₃, ρ) (t₂, ρ)) 1 := by
    intro f ρ hfb
    rw [pushChain_single]
    change boundaryPos 1 (Finsupp.single (f.comp (chartSimplex T)) 1) = _
    rw [boundaryPos_single, Fin.sum_univ_three]
    have hf0 : (f.comp (chartSimplex T)).comp (faceMap 1 0) = stdEdge U (t₁, ρ) (t₂, ρ) := by
      refine ContinuousMap.ext fun p => ?_
      have hs := hsum p
      have h1 : (stdToFloer2 (faceMap 1 0 p)).1 1 = 1 := by change p.1 0 + p.1 1 = 1; exact hs
      have h0 : (stdToFloer2 (faceMap 1 0 p)).1 0 = p.1 1 := rfl
      change f (T.param (stdToFloer2 (faceMap 1 0 p))) = _
      rw [T.second _ h1, h0, hfb]
      change annMap _ = annMap (p.1 0 * t₁ + p.1 1 * t₂, p.1 0 * ρ + p.1 1 * ρ)
      congr 1; apply Prod.ext
      · dsimp only [t₁, t₂]
        have : p.1 0 = 1 - p.1 1 := by linarith only [hs]
        rw [this]; ring
      · calc ρ = (p.1 0 + p.1 1) * ρ := by rw [hs, one_mul]
          _ = p.1 0 * ρ + p.1 1 * ρ := by ring
    have hf1 : (f.comp (chartSimplex T)).comp (faceMap 1 1) = stdEdge U (t₃, ρ) (t₂, ρ) := by
      refine ContinuousMap.ext fun p => ?_
      have hs := hsum p
      have heq : (stdToFloer2 (faceMap 1 1 p)).1 0 = (stdToFloer2 (faceMap 1 1 p)).1 1 := by
        change p.1 1 = 0 + p.1 1; ring
      have h0 : (stdToFloer2 (faceMap 1 1 p)).1 0 = p.1 1 := rfl
      change f (T.param (stdToFloer2 (faceMap 1 1 p))) = _
      rw [T.third _ heq, h0, hfb]
      change annMap _ = annMap (p.1 0 * t₃ + p.1 1 * t₂, p.1 0 * ρ + p.1 1 * ρ)
      congr 1; apply Prod.ext
      · dsimp only [t₂, t₃]
        have : p.1 0 = 1 - p.1 1 := by linarith only [hs]
        rw [this]; ring
      · calc ρ = (p.1 0 + p.1 1) * ρ := by rw [hs, one_mul]
          _ = p.1 0 * ρ + p.1 1 * ρ := by ring
    have hf2 : (f.comp (chartSimplex T)).comp (faceMap 1 2) = stdEdge U (0, ρ) (t₁, ρ) := by
      refine ContinuousMap.ext fun p => ?_
      have hs := hsum p
      have h0 : (stdToFloer2 (faceMap 1 2 p)).1 0 = 0 := rfl
      have h1 : (stdToFloer2 (faceMap 1 2 p)).1 1 = p.1 1 := by change p.1 1 + 0 = p.1 1; ring
      change f (T.param (stdToFloer2 (faceMap 1 2 p))) = _
      rw [T.first _ h0, h1, hfb]
      change annMap _ = annMap (p.1 0 * 0 + p.1 1 * t₁, p.1 0 * ρ + p.1 1 * ρ)
      congr 1; apply Prod.ext
      · dsimp only [t₁]; ring
      · calc ρ = (p.1 0 + p.1 1) * ρ := by rw [hs, one_mul]
          _ = p.1 0 * ρ + p.1 1 * ρ := by ring
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, neg_mul,
      show ((-1 : ℤ) ^ 2) = 1 from by norm_num, hf0, hf1, hf2, Finsupp.single_neg]
    abel
  exact ⟨hbd botMap (-1) botMap_boundary, hbd topMap 1 topMap_boundary⟩

/-- The decomposed fundamental `2`-cycle `bot + ann - top` on `AN.RiemannSphere`. -/
def decompChain (T : TriangleChart) : Chain 2 AN.RiemannSphere :=
  pushChain botMap 2 (Finsupp.single (chartSimplex T) 1) +
    stdAnnulusChain ⟨annMap, continuous_annMap⟩ -
    pushChain topMap 2 (Finsupp.single (chartSimplex T) 1)

theorem decompChain_mem_cycles (T : TriangleChart) :
    decompChain T ∈ relCycles (∅ : Set AN.RiemannSphere) 2 := by
  have hbd : boundary 2 (decompChain T) = 0 := by
    unfold decompChain
    rw [map_sub, map_add, boundary_stdAnnulusChain_annMap,
      (chartSimplex_boundary_edges T).1, (chartSimplex_boundary_edges T).2]
    abel
  change boundary 2 (decompChain T) ∈ relChains (∅ : Set AN.RiemannSphere) 1
  rw [hbd]
  exact Submodule.zero_mem _

theorem relClass_decompChain (T : TriangleChart) :
    relClass (decompChain T) (decompChain_mem_cycles T) = sphereFundClass := by
  refine riemannSphere_eq_of_absToRel_zero (OnePoint.some 0) ?_
  have hLoc := (ClassCollapseSurface.Basic.proved AN.riemannSphereSurface).2.1 (OnePoint.some 0)
  refine hLoc ?_ (isFundamentalClass_sphereFundClass (OnePoint.some 0))
  let z0 : AN.RiemannSphere := OnePoint.some 0
  have hcycle_rel : decompChain T ∈ relCycles ({z0}ᶜ : Set AN.RiemannSphere) 2 := by
    have hbd : boundary 2 (decompChain T) = 0 := by
      unfold decompChain
      rw [map_sub, map_add, boundary_stdAnnulusChain_annMap,
        (chartSimplex_boundary_edges T).1, (chartSimplex_boundary_edges T).2]
      abel
    change boundary 2 (decompChain T) ∈ relChains ({z0}ᶜ : Set AN.RiemannSphere) 1
    rw [hbd]; exact Submodule.zero_mem _
  -- `annMap` and `topMap` never hit `OnePoint.some 0`, so only `botMap ∘ chartSimplex T` contributes.
  have hbot_bdry : ∀ w : stdSimplex ℝ (Fin 3), ∀ k : Fin 3, w.1 k = 0 →
      botMap (chartSimplex T w) ∈ ({z0}ᶜ : Set AN.RiemannSphere) := by
    intro w k hk h
    rw [Set.mem_singleton_iff] at h
    have hval := Option.some.inj h
    have hexp : (Real.exp (-1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hzero : (chartSimplex T w).val = 0 := (mul_eq_zero.mp hval).resolve_left hexp
    have hnorm : ‖(chartSimplex T w).val‖ = 1 := by
      change ‖(T.param (stdToFloer2 w)).val‖ = 1
      fin_cases k
      · have hk0 : w.1 0 = 0 := hk
        have h1 : (stdToFloer2 w).val 1 = 1 := by
          have hs := w.2.2; rw [Fin.sum_univ_three] at hs
          change w.1 1 + w.1 2 = 1; linarith only [hs, hk0]
        rw [T.second _ h1]; exact (turn _).property
      · have hk1 : w.1 1 = 0 := hk
        have heq : (stdToFloer2 w).val 0 = (stdToFloer2 w).val 1 := by
          change w.1 2 = w.1 1 + w.1 2; linarith only [hk1]
        rw [T.third _ heq]; exact (turn _).property
      · have h0 : (stdToFloer2 w).val 0 = 0 := hk
        rw [T.first _ h0]; exact (turn _).property
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hbot_cyc : Finsupp.single (botMap.comp (chartSimplex T)) (1 : ℤ) ∈
      relCycles ({z0}ᶜ : Set AN.RiemannSphere) 2 :=
    ClassBiholo.mem_relCycles_of_boundary _ hbot_bdry
  have hann_mem : stdAnnulusChain ⟨annMap, continuous_annMap⟩ ∈
      relChains ({z0}ᶜ : Set AN.RiemannSphere) 2 := by
    have htri : ∀ a b c m, Finsupp.single (stdTriSimplex ⟨annMap, continuous_annMap⟩ a b c) m ∈
        relChains ({z0}ᶜ : Set AN.RiemannSphere) 2 := fun a b c m => by
      refine Finsupp.single_mem_supported ℤ _ ?_
      rintro _ ⟨w, rfl⟩
      intro h
      rw [Set.mem_singleton_iff] at h
      exact Complex.exp_ne_zero _ (Option.some.inj h)
    unfold stdAnnulusChain
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (htri _ _ _ _) (htri _ _ _ _)) (htri _ _ _ _))
      (htri _ _ _ _)) (htri _ _ _ _)) (htri _ _ _ _)
  have htop_mem : pushChain topMap 2 (Finsupp.single (chartSimplex T) 1) ∈
      relChains ({z0}ᶜ : Set AN.RiemannSphere) 2 := by
    rw [pushChain_single]
    refine Finsupp.single_mem_supported ℤ _ ?_
    rintro _ ⟨w, rfl⟩
    intro h
    rw [Set.mem_singleton_iff] at h
    change AN.RiemannSphere.inv (OnePoint.some _) = OnePoint.some 0 at h
    have hinv := congrArg AN.RiemannSphere.inv h
    rw [AN.RiemannSphere.inv_inv, AN.RiemannSphere.inv_coe, if_pos rfl] at hinv
    exact OnePoint.coe_ne_infty _ hinv
  have hreduce : absToRel ({z0}ᶜ : Set AN.RiemannSphere) 2
        (relClass (decompChain T) (decompChain_mem_cycles T)) =
      relClass (Finsupp.single (botMap.comp (chartSimplex T)) 1) hbot_cyc := by
    rw [absToRel_class ({z0}ᶜ) 2 (decompChain_mem_cycles T) hcycle_rel]
    refine (Submodule.Quotient.eq _).2 ?_
    change decompChain T - Finsupp.single (botMap.comp (chartSimplex T)) 1 ∈
      relBoundaries ({z0}ᶜ : Set AN.RiemannSphere) 2
    have hsub : decompChain T - Finsupp.single (botMap.comp (chartSimplex T)) 1 =
        stdAnnulusChain ⟨annMap, continuous_annMap⟩ -
          pushChain topMap 2 (Finsupp.single (chartSimplex T) 1) := by
      unfold decompChain; rw [pushChain_single]; abel
    rw [hsub]
    exact Submodule.mem_sup_right (Submodule.sub_mem _ hann_mem htop_mem)
  -- Straight-line homotopy in `ℂ` from the equilateral triangle `e⁻¹ · (1, ω, ω²)` to `botMap ∘ chartSimplex T`.
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  let v0 : ℂ := (e1 : ℂ) * Complex.exp 0
  let v1 : ℂ := (e1 : ℂ) * Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I)
  let v2 : ℂ := (e1 : ℂ) * Complex.exp ((4 * Real.pi / 3 : ℝ) * Complex.I)
  let σ₀ : Simplex 2 AN.RiemannSphere :=
    ⟨fun w => OnePoint.some (AN.triangleMap v0 v1 v2 w),
      OnePoint.continuous_coe.comp (ClassBiholo.continuous_triangleMap v0 v1 v2)⟩
  let H : C(unitInterval × stdSimplex ℝ (Fin 3), AN.RiemannSphere) :=
    ⟨fun q => OnePoint.some (Complex.ofReal (1 - (q.1 : ℝ)) * AN.triangleMap v0 v1 v2 q.2 +
        Complex.ofReal (q.1 : ℝ) * ((e1 : ℂ) * (chartSimplex T q.2).val)),
      OnePoint.continuous_coe.comp
        (((Complex.continuous_ofReal.comp (continuous_const.sub
            (continuous_subtype_val.comp continuous_fst))).mul
          ((ClassBiholo.continuous_triangleMap v0 v1 v2).comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.mul
            (continuous_subtype_val.comp ((chartSimplex T).continuous.comp continuous_snd)))))⟩
  have hcos_pos : ∀ x : ℝ, -(Real.pi / 2) < x → x < Real.pi / 2 → 0 < Real.cos x :=
    fun x h1 h2 => Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hH_bdry : ∀ (s : unitInterval) (w : stdSimplex ℝ (Fin 3)) (k : Fin 3),
      w.1 k = 0 → H (s, w) ∈ ({z0}ᶜ : Set AN.RiemannSphere) := by
    intro s w k hk hz
    rw [Set.mem_singleton_iff] at hz
    have hzero := Option.some.inj hz
    have hsum_w : w.1 0 + w.1 1 + w.1 2 = 1 := by
      have := w.2.2; rw [Fin.sum_univ_three] at this; exact this
    have hpi := Real.pi_pos
    have hpos_comb : ∀ (θ : ℝ) (z : ℂ),
        0 < (Complex.exp ((-θ : ℝ) * Complex.I) * z).re → z ≠ 0 := by
      intro θ z hre hz0; rw [hz0, mul_zero, Complex.zero_re] at hre; linarith only [hre]
    have hrot : ∀ (θ γ : ℝ),
        (Complex.exp ((-θ : ℝ) * Complex.I) * ((e1 : ℂ) * Complex.exp ((γ : ℂ) * Complex.I))).re =
          e1 * Real.cos (γ - θ) := fun θ γ => by
      have h1 : Complex.exp ((-θ : ℝ) * Complex.I) * ((e1 : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)) =
          (e1 : ℂ) * Complex.exp (((γ - θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [h1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hturn_exp : ∀ t : ℝ, (turn (t : AN.FloerTime)).val =
        Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := fun t => by
      rw [turn_real]; change (Circle.exp (2 * Real.pi * t) : ℂ) = _; exact Circle.coe_exp _
    fin_cases k
    · -- Face `w.1 0 = 0`, θ = π: angles in [2π/3, 4π/3]
      have hk0 : w.1 0 = 0 := hk
      have h1 : (stdToFloer2 w).val 1 = 1 := by change w.1 1 + w.1 2 = 1; linarith only [hsum_w, hk0]
      have hchar : (chartSimplex T w).val =
          Complex.exp (((2 * Real.pi * ((1 + w.1 2) / 3) : ℝ) : ℂ) * Complex.I) := by
        change (T.param (stdToFloer2 w)).val = _
        rw [T.second _ h1]
        exact hturn_exp ((1 + w.1 2) / 3)
      have htri : AN.triangleMap v0 v1 v2 w = (w.1 1 : ℂ) * v1 + (w.1 2 : ℂ) * v2 := by
        unfold AN.triangleMap; rw [hk0, zero_smul, zero_add]; simp [Complex.real_smul]
      refine hpos_comb Real.pi _ ?_ hzero
      rw [htri, hchar, mul_add, Complex.add_re,
        mul_left_comm _ ((1 - (s : ℝ) : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_left_comm _ ((s : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_add, Complex.add_re,
        mul_left_comm _ (w.1 1 : ℂ), Complex.re_ofReal_mul,
        mul_left_comm _ (w.1 2 : ℂ), Complex.re_ofReal_mul]
      dsimp only [v1, v2]
      rw [hrot, hrot, hrot]
      have hw1 : 0 ≤ w.1 1 := w.2.1 1
      have hw2 : 0 ≤ w.1 2 := w.2.1 2
      have hw2le : w.1 2 ≤ 1 := by linarith only [hsum_w, hk0, hw1]
      have hc1 : 0 < Real.cos (2 * Real.pi / 3 - Real.pi) :=
        hcos_pos _ (by linarith only [hpi]) (by linarith only [hpi])
      have hc2 : 0 < Real.cos (4 * Real.pi / 3 - Real.pi) :=
        hcos_pos _ (by linarith only [hpi]) (by linarith only [hpi])
      have hc3 : 0 < Real.cos (2 * Real.pi * ((1 + w.1 2) / 3) - Real.pi) :=
        hcos_pos _ (by nlinarith only [hpi, hw2]) (by nlinarith only [hpi, hw2le])
      have hA : 0 < w.1 1 * (e1 * Real.cos (2 * Real.pi / 3 - Real.pi)) +
          w.1 2 * (e1 * Real.cos (4 * Real.pi / 3 - Real.pi)) := by
        have hp1 : 0 < e1 * Real.cos (2 * Real.pi / 3 - Real.pi) := mul_pos he1_pos hc1
        have hp2 : 0 < e1 * Real.cos (4 * Real.pi / 3 - Real.pi) := mul_pos he1_pos hc2
        by_cases h10 : w.1 1 = 0
        · have h21 : w.1 2 = 1 := by linarith only [hsum_w, hk0, h10]
          rw [h10, h21]; linarith only [hp2]
        · have h1p : 0 < w.1 1 := lt_of_le_of_ne hw1 (Ne.symm h10)
          nlinarith only [h1p, hw2, hp1, hp2]
      have hB : 0 < e1 * Real.cos (2 * Real.pi * ((1 + w.1 2) / 3) - Real.pi) :=
        mul_pos he1_pos hc3
      by_cases hs0 : (s : ℝ) = 0
      · rw [hs0]; linarith only [hA]
      · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        nlinarith only [hsp, s.2.2, hA, hB]
    · -- Face `w.1 1 = 0`, θ = 5π/3: angles in [4π/3, 2π]
      have hk1 : w.1 1 = 0 := hk
      have heq : (stdToFloer2 w).val 0 = (stdToFloer2 w).val 1 := by
        change w.1 2 = w.1 1 + w.1 2; linarith only [hk1]
      have hchar : (chartSimplex T w).val =
          Complex.exp (((2 * Real.pi * (1 - w.1 2 / 3) : ℝ) : ℂ) * Complex.I) := by
        change (T.param (stdToFloer2 w)).val = _
        rw [T.third _ heq]
        exact hturn_exp (1 - w.1 2 / 3)
      have hv0' : v0 = (e1 : ℂ) * Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
        dsimp only [v0]; rw [Complex.exp_zero]; push_cast; rw [Complex.exp_two_pi_mul_I]
      have htri : AN.triangleMap v0 v1 v2 w = (w.1 0 : ℂ) * v0 + (w.1 2 : ℂ) * v2 := by
        unfold AN.triangleMap; rw [hk1, zero_smul, add_zero]; simp [Complex.real_smul]
      refine hpos_comb (5 * Real.pi / 3) _ ?_ hzero
      rw [htri, hv0', hchar, mul_add, Complex.add_re,
        mul_left_comm _ ((1 - (s : ℝ) : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_left_comm _ ((s : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_add, Complex.add_re,
        mul_left_comm _ (w.1 0 : ℂ), Complex.re_ofReal_mul,
        mul_left_comm _ (w.1 2 : ℂ), Complex.re_ofReal_mul]
      dsimp only [v2]
      rw [hrot, hrot, hrot]
      have hw0 : 0 ≤ w.1 0 := w.2.1 0
      have hw2 : 0 ≤ w.1 2 := w.2.1 2
      have hw2le : w.1 2 ≤ 1 := by linarith only [hsum_w, hk1, hw0]
      have hc0 : 0 < Real.cos (2 * Real.pi - 5 * Real.pi / 3) :=
        hcos_pos _ (by linarith only [hpi]) (by linarith only [hpi])
      have hc2 : 0 < Real.cos (4 * Real.pi / 3 - 5 * Real.pi / 3) :=
        hcos_pos _ (by linarith only [hpi]) (by linarith only [hpi])
      have hc3 : 0 < Real.cos (2 * Real.pi * (1 - w.1 2 / 3) - 5 * Real.pi / 3) :=
        hcos_pos _ (by nlinarith only [hpi, hw2le]) (by nlinarith only [hpi, hw2])
      have hA : 0 < w.1 0 * (e1 * Real.cos (2 * Real.pi - 5 * Real.pi / 3)) +
          w.1 2 * (e1 * Real.cos (4 * Real.pi / 3 - 5 * Real.pi / 3)) := by
        have hp0 : 0 < e1 * Real.cos (2 * Real.pi - 5 * Real.pi / 3) := mul_pos he1_pos hc0
        have hp2 : 0 < e1 * Real.cos (4 * Real.pi / 3 - 5 * Real.pi / 3) := mul_pos he1_pos hc2
        by_cases h00 : w.1 0 = 0
        · have h21 : w.1 2 = 1 := by linarith only [hsum_w, hk1, h00]
          rw [h00, h21]; linarith only [hp2]
        · have h0p : 0 < w.1 0 := lt_of_le_of_ne hw0 (Ne.symm h00)
          nlinarith only [h0p, hw2, hp0, hp2]
      have hB : 0 < e1 * Real.cos (2 * Real.pi * (1 - w.1 2 / 3) - 5 * Real.pi / 3) :=
        mul_pos he1_pos hc3
      by_cases hs0 : (s : ℝ) = 0
      · rw [hs0]; linarith only [hA]
      · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        nlinarith only [hsp, s.2.2, hA, hB]
    · -- Face `w.1 2 = 0`, θ = π/3: angles in [0, 2π/3]
      have hk2 : w.1 2 = 0 := hk
      have h0 : (stdToFloer2 w).val 0 = 0 := hk2
      have h1 : (stdToFloer2 w).val 1 = w.1 1 := by change w.1 1 + w.1 2 = w.1 1; linarith only [hk2]
      have hchar : (chartSimplex T w).val =
          Complex.exp (((2 * Real.pi * (w.1 1 / 3) : ℝ) : ℂ) * Complex.I) := by
        change (T.param (stdToFloer2 w)).val = _
        rw [T.first _ h0, h1]
        exact hturn_exp (w.1 1 / 3)
      have hv0' : v0 = (e1 : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [v0]; simp
      have htri : AN.triangleMap v0 v1 v2 w = (w.1 0 : ℂ) * v0 + (w.1 1 : ℂ) * v1 := by
        unfold AN.triangleMap; rw [hk2, zero_smul, add_zero]; simp [Complex.real_smul]
      refine hpos_comb (Real.pi / 3) _ ?_ hzero
      rw [htri, hv0', hchar, mul_add, Complex.add_re,
        mul_left_comm _ ((1 - (s : ℝ) : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_left_comm _ ((s : ℝ) : ℂ), Complex.re_ofReal_mul,
        mul_add, Complex.add_re,
        mul_left_comm _ (w.1 0 : ℂ), Complex.re_ofReal_mul,
        mul_left_comm _ (w.1 1 : ℂ), Complex.re_ofReal_mul]
      dsimp only [v1]
      rw [hrot, hrot, hrot]
      have hw0 : 0 ≤ w.1 0 := w.2.1 0
      have hw1 : 0 ≤ w.1 1 := w.2.1 1
      have hw1le : w.1 1 ≤ 1 := by linarith only [hsum_w, hk2, hw0]
      have hc0 : 0 < Real.cos (0 - Real.pi / 3) :=
        hcos_pos _ (by linarith only [hpi]) (by linarith only [hpi])
      have hc1 : 0 < Real.cos (2 * Real.pi / 3 - Real.pi / 3) :=
        hcos_pos _ (by linarith only [hpi]) (by linarith only [hpi])
      have hc3 : 0 < Real.cos (2 * Real.pi * (w.1 1 / 3) - Real.pi / 3) :=
        hcos_pos _ (by nlinarith only [hpi, hw1]) (by nlinarith only [hpi, hw1le])
      have hA : 0 < w.1 0 * (e1 * Real.cos (0 - Real.pi / 3)) +
          w.1 1 * (e1 * Real.cos (2 * Real.pi / 3 - Real.pi / 3)) := by
        have hp0 : 0 < e1 * Real.cos (0 - Real.pi / 3) := mul_pos he1_pos hc0
        have hp1 : 0 < e1 * Real.cos (2 * Real.pi / 3 - Real.pi / 3) := mul_pos he1_pos hc1
        by_cases h00 : w.1 0 = 0
        · have h11 : w.1 1 = 1 := by linarith only [hsum_w, hk2, h00]
          rw [h00, h11]; linarith only [hp1]
        · have h0p : 0 < w.1 0 := lt_of_le_of_ne hw0 (Ne.symm h00)
          nlinarith only [h0p, hw1, hp0, hp1]
      have hB : 0 < e1 * Real.cos (2 * Real.pi * (w.1 1 / 3) - Real.pi / 3) :=
        mul_pos he1_pos hc3
      by_cases hs0 : (s : ℝ) = 0
      · rw [hs0]; linarith only [hA]
      · have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
        nlinarith only [hsp, s.2.2, hA, hB]
  have hH0 : ∀ w, σ₀ w = H (0, w) := fun w => by
    change OnePoint.some (AN.triangleMap v0 v1 v2 w) = OnePoint.some _
    simp
  have hH1 : ∀ w, (botMap.comp (chartSimplex T)) w = H (1, w) := fun w => by
    change OnePoint.some ((e1 : ℂ) * (chartSimplex T w).val) = OnePoint.some _
    simp
  have hc0_rel : Finsupp.single σ₀ (1 : ℤ) ∈ relCycles ({z0}ᶜ : Set AN.RiemannSphere) 2 :=
    ClassBiholo.mem_relCycles_of_boundary σ₀ fun w k hk => by rw [hH0 w]; exact hH_bdry 0 w k hk
  have hrel_eq : absToRel ({z0}ᶜ : Set AN.RiemannSphere) 2
        (relClass (decompChain T) (decompChain_mem_cycles T)) =
      relClass (Finsupp.single σ₀ 1) hc0_rel := by
    rw [hreduce]
    exact (ClassBiholo.class_eq_of_homotopy H hH_bdry σ₀ (botMap.comp (chartSimplex T))
      hH0 hH1 hc0_rel hbot_cyc).symm
  have hchart0 : chartAt ℂ z0 = AN.RiemannSphere.chart0 := by
    show (if z0 = OnePoint.infty then AN.RiemannSphere.chartInf else AN.RiemannSphere.chart0) = _
    rw [if_neg (OnePoint.coe_ne_infty 0)]
  have hv0_re_im : v0.re = e1 ∧ v0.im = 0 := by
    simp [v0]
  have hv1_re_im : v1.re = e1 * (-1 / 2) ∧ v1.im = e1 * (Real.sqrt 3 / 2) := by
    have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    dsimp only [v1]
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hc, hs]
    exact ⟨rfl, rfl⟩
  have hv2_re_im : v2.re = e1 * (-1 / 2) ∧ v2.im = e1 * (-(Real.sqrt 3 / 2)) := by
    have hc : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    have hs : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
    dsimp only [v2]
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hc, hs]
    exact ⟨rfl, rfl⟩
  have hpos : AN.IsPositiveTriangle v0 v1 v2 := by
    unfold AN.IsPositiveTriangle
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      hv0_re_im.1, hv0_re_im.2, hv1_re_im.1, hv1_re_im.2, hv2_re_im.1, hv2_re_im.2]
    have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have he1_sq : 0 < e1 * e1 := mul_pos he1_pos he1_pos
    nlinarith only [he1_sq, hsq]
  have hint : chartAt ℂ z0 z0 ∈ interior (convexHull ℝ ({v0, v1, v2} : Set ℂ)) := by
    have hcz : chartAt ℂ z0 z0 = 0 := by rw [hchart0]; rfl
    rw [hcz]
    let r : ℝ := e1 / 4
    have hr_pos : 0 < r := by positivity
    have hsq : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hball : Metric.ball (0 : ℂ) r ⊆ convexHull ℝ ({v0, v1, v2} : Set ℂ) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_eq_abs] at hz
      have hre : |z.re| < r := lt_of_le_of_lt (Complex.abs_re_le_abs z) hz
      have him : |z.im| < r := lt_of_le_of_lt (Complex.abs_im_le_abs z) hz
      have hre1 : -r < z.re ∧ z.re < r := abs_lt.mp hre
      have him1 : -r < z.im ∧ z.im < r := abs_lt.mp him
      let w0 : ℝ := 1 / 3 + (2 / (3 * e1)) * z.re
      let w1 : ℝ := 1 / 3 - (1 / (3 * e1)) * z.re + (1 / (e1 * Real.sqrt 3)) * z.im
      let w2 : ℝ := 1 / 3 - (1 / (3 * e1)) * z.re - (1 / (e1 * Real.sqrt 3)) * z.im
      have hsq_pos : 0 < Real.sqrt 3 := by linarith only [hsq]
      have hw0 : 0 ≤ w0 := by
        dsimp only [w0, r] at hre1 ⊢
        have h1 : (2 / (3 * e1)) * (-(e1 / 4)) < (2 / (3 * e1)) * z.re :=
          mul_lt_mul_of_pos_left hre1.1 (by positivity)
        have h2 : (2 / (3 * e1)) * (-(e1 / 4)) = -1 / 6 := by field_simp [he1_pos.ne']; ring
        linarith only [h1, h2]
      have hw1 : 0 ≤ w1 := by
        dsimp only [w1, r] at hre1 him1 ⊢
        have h1 : (1 / (3 * e1)) * z.re < (1 / (3 * e1)) * (e1 / 4) :=
          mul_lt_mul_of_pos_left hre1.2 (by positivity)
        have h2 : (1 / (3 * e1)) * (e1 / 4) = 1 / 12 := by field_simp [he1_pos.ne']; ring
        have h3 : (1 / (e1 * Real.sqrt 3)) * (-(e1 / 4)) < (1 / (e1 * Real.sqrt 3)) * z.im :=
          mul_lt_mul_of_pos_left him1.1 (by positivity)
        have h4 : -1 / 4 < (1 / (e1 * Real.sqrt 3)) * (-(e1 / 4)) := by
          have : (1 / (e1 * Real.sqrt 3)) * (-(e1 / 4)) = -(1 / (4 * Real.sqrt 3)) := by
            field_simp [he1_pos.ne', hsq_pos.ne']; ring
          rw [this]
          have : 1 / (4 * Real.sqrt 3) < 1 / 4 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsq]
          linarith only [this]
        linarith only [h1, h2, h3, h4]
      have hw2 : 0 ≤ w2 := by
        dsimp only [w2, r] at hre1 him1 ⊢
        have h1 : (1 / (3 * e1)) * z.re < (1 / (3 * e1)) * (e1 / 4) :=
          mul_lt_mul_of_pos_left hre1.2 (by positivity)
        have h2 : (1 / (3 * e1)) * (e1 / 4) = 1 / 12 := by field_simp [he1_pos.ne']; ring
        have h3 : (1 / (e1 * Real.sqrt 3)) * z.im < (1 / (e1 * Real.sqrt 3)) * (e1 / 4) :=
          mul_lt_mul_of_pos_left him1.2 (by positivity)
        have h4 : (1 / (e1 * Real.sqrt 3)) * (e1 / 4) < 1 / 4 := by
          have : (1 / (e1 * Real.sqrt 3)) * (e1 / 4) = 1 / (4 * Real.sqrt 3) := by
            field_simp [he1_pos.ne', hsq_pos.ne']; ring
          rw [this]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsq]
        linarith only [h1, h2, h3, h4]
      have hwsum : w0 + w1 + w2 = 1 := by dsimp only [w0, w1, w2]; ring
      have hz_eq : z = w0 • v0 + w1 • v1 + w2 • v2 := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
            hv0_re_im.1, hv1_re_im.1, hv2_re_im.1]
          dsimp only [w0, w1, w2]
          field_simp [he1_pos.ne']
          ring
        · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul,
            hv0_re_im.2, hv1_re_im.2, hv2_re_im.2]
          dsimp only [w0, w1, w2]
          field_simp [he1_pos.ne', hsq_pos.ne']
          ring
      rw [hz_eq]
      exact mem_convexHull_triple hw0 hw1 hw2 hwsum
    exact mem_interior.mpr ⟨Metric.ball 0 r, hball, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
  refine ⟨σ₀, v0, v1, v2, hc0_rel, hpos, hint, ?_, ?_, hrel_eq⟩
  · intro p; rw [hchart0]; trivial
  · intro p; rw [hchart0]; rfl

/-! ### Universal chain identity for any continuous map `g : AN.RiemannSphere → X` -/

/-- For any continuous `g : AN.RiemannSphere → X` and `T : TriangleChart`, `AN.sphereChain g`
equals `bot + ann - top` modulo `AN.FloerCap.boundaries X`. -/
theorem sphereChain_sub_decomp_mem_boundaries {X : Type} [TopologicalSpace X]
    (T : TriangleChart) (g : C(AN.RiemannSphere, X)) :
    AN.sphereChain g -
      (FreeAbelianGroup.of (fun q => g (botMap (T.param q))) +
        AN.annulusChain (fun q => g (annMap q)) -
        FreeAbelianGroup.of (fun q => g (topMap (T.param q)))) ∈
      AN.FloerCap.boundaries X := by
  have hrel : homologyMap g 2 sphereFundClass =
      homologyMap g 2 (relClass (decompChain T) (decompChain_mem_cycles T)) := by
    rw [relClass_decompChain T]
  change relClass (pushChain g 2 sphereParamCycle) _ =
      relClass (pushChain g 2 (decompChain T)) _ at hrel
  have hmem : pushChain g 2 sphereParamCycle - pushChain g 2 (decompChain T) ∈
      relBoundaries (∅ : Set X) 2 := by
    have hq : (⟨pushChain g 2 sphereParamCycle, pushChain_relCycles g (fun _ h => h.elim) 2 sphereParamCycle_mem_cycles⟩ -
        ⟨pushChain g 2 (decompChain T), pushChain_relCycles g (fun _ h => h.elim) 2 (decompChain_mem_cycles T)⟩ :
        relCycles (∅ : Set X) 2) ∈
        (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype :=
      (Submodule.Quotient.eq _).mp hrel
    exact hq
  rw [mem_relBoundaries_iff_mem_floerBoundaries, map_sub, chainToFloer_push_sphereParamCycle g] at hmem
  have hdecomp : chainToFloer (pushChain g 2 (decompChain T)) =
      FreeAbelianGroup.of (fun q => g (botMap (T.param q))) +
        AN.annulusChain (fun q => g (annMap q)) -
        FreeAbelianGroup.of (fun q => g (topMap (T.param q))) := by
    unfold decompChain
    rw [map_sub, map_add, map_sub, map_add, pushChain_stdAnnulusChain,
      chainToFloer_stdAnnulusChain, pushChain_single, pushChain_single,
      pushChain_single, pushChain_single, chainToFloer_single_one, chainToFloer_single_one]
    congr 1
    · congr 1
      · congr 1; funext q
        change g (botMap (T.param (stdToFloer2 (stdToFloer2.symm q)))) = _
        rw [Homeomorph.apply_symm_apply]
    · congr 1; funext q
      change g (topMap (T.param (stdToFloer2 (stdToFloer2.symm q)))) = _
      rw [Homeomorph.apply_symm_apply]
  rwa [hdecomp] at hmem

/-! ### Standard capped cylinder sphere `stdCappedSphere` and `extendCap` homology -/

/-- Continuity of `AN.compactifiedCylinderMap U γ₀ γ₁` on `ℝ × ℝ` when `U` is continuous and
uniformly asymptotic to `γ₀`, `γ₁`. -/
theorem continuous_compactifiedCylinderMap {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.AngleCircle → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U γ₀ atBot)
    (hpos : AN.TendstoLoopUniformly U γ₁ atTop) :
    Continuous (AN.compactifiedCylinderMap U γ₀ γ₁) := by
  rw [continuous_iff_continuousAt]
  intro ⟨t₀, ρ₀⟩
  have hcoe : Continuous (fun r : ℝ => (r : AN.AngleCircle)) := continuous_quot_mk
  by_cases h1 : ρ₀ < -1
  · have hopen : IsOpen {q : ℝ × ℝ | q.2 < -1} := isOpen_Iio.preimage continuous_snd
    have hcont : ContinuousAt (fun q : ℝ × ℝ => γ₀ (q.1 : AN.AngleCircle)) (t₀, ρ₀) :=
      (hγ₀.comp (hcoe.comp continuous_fst)).continuousAt
    refine hcont.congr ?_
    filter_upwards [hopen.mem_nhds h1] with q hq
    simp only [AN.compactifiedCylinderMap, if_pos (le_of_lt hq)]
  · by_cases h2 : 1 < ρ₀
    · have hopen : IsOpen {q : ℝ × ℝ | 1 < q.2} := isOpen_Ioi.preimage continuous_snd
      have hcont : ContinuousAt (fun q : ℝ × ℝ => γ₁ (q.1 : AN.AngleCircle)) (t₀, ρ₀) :=
        (hγ₁.comp (hcoe.comp continuous_fst)).continuousAt
      refine hcont.congr ?_
      filter_upwards [hopen.mem_nhds h2] with q hq
      have hnot : ¬ q.2 ≤ -1 := by linarith only [hq]
      simp only [AN.compactifiedCylinderMap, if_neg hnot, if_pos (le_of_lt hq)]
    · by_cases h3 : ρ₀ = -1
      · subst h3
        rw [ContinuousAt]
        have hval : AN.compactifiedCylinderMap U γ₀ γ₁ (t₀, -1) = γ₀ (t₀ : AN.AngleCircle) := by
          simp only [AN.compactifiedCylinderMap, le_refl, ↓reduceIte]
        rw [hval]
        intro V hV
        obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := mem_nhds_iff.mp hV
        -- Use `hneg` on the open neighborhood of the graph of `γ₀` given by `W₀` near `t₀`
        let O_t : Set AN.AngleCircle := γ₀ ⁻¹' W₀
        have hOt_open : IsOpen O_t := hW₀_open.preimage hγ₀
        have ht₀_mem : (t₀ : AN.AngleCircle) ∈ O_t := hW₀_mem
        obtain ⟨K, hK_mem, hK_closed, hK_sub⟩ :=
          exists_mem_nhds_isClosed_subset (hOt_open.mem_nhds ht₀_mem)
        let W : Set (X × AN.AngleCircle) := (W₀ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ)
        have hW_open : IsOpen W := (hW₀_open.prod isOpen_univ).union
          (isOpen_univ.prod hK_closed.isOpen_compl)
        have hW_graph : ∀ t : AN.AngleCircle, (γ₀ t, t) ∈ W := fun t => by
          by_cases ht : t ∈ K
          · exact Or.inl ⟨hK_sub ht, trivial⟩
          · exact Or.inr ⟨trivial, ht⟩
        obtain ⟨S, hS⟩ := Filter.eventually_atBot.mp (hneg W hW_open hW_graph)
        have hdiv : Tendsto (fun ρ : ℝ => ρ / (1 - ρ ^ 2)) (𝓝[>] (-1 : ℝ)) atBot := by
          have hnum : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] (-1 : ℝ)) (𝓝 (-1 : ℝ)) :=
            continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
          have hden : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[>] (-1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have hc : Continuous (fun ρ : ℝ => 1 - ρ ^ 2) :=
                continuous_const.sub (continuous_id.pow 2)
              have hlim : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
                have := hc.continuousAt (x := (-1 : ℝ)).tendsto
                simpa using this
              exact hlim.mono_left nhdsWithin_le_nhds
            · have hlt1 : {ρ : ℝ | ρ < 1} ∈ 𝓝 (-1 : ℝ) :=
                isOpen_Iio.mem_nhds (by norm_num)
              filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt1] with ρ hρ1 hρ2
              change 0 < 1 - ρ ^ 2
              have h1' : -1 < ρ := hρ1
              have h2' : ρ < 1 := hρ2
              nlinarith only [h1', h2']
          have hinv : Tendsto (fun ρ : ℝ => (1 - ρ ^ 2)⁻¹) (𝓝[>] (-1 : ℝ)) atTop :=
            tendsto_inv_nhdsGT_zero.comp hden
          have hmul := Filter.Tendsto.neg_mul_atTop (by norm_num : (-1 : ℝ) < 0) hnum hinv
          simpa only [div_eq_mul_inv] using hmul
        obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
          (hdiv.eventually (Filter.eventually_le_atBot S))
        have hK_real : (fun t : ℝ => (t : AN.AngleCircle)) ⁻¹' K ∈ 𝓝 t₀ :=
          hcoe.continuousAt.preimage_mem_nhds hK_mem
        have hρ_nhds : {ρ : ℝ | ρ < -1 + min δ 1} ∈ 𝓝 (-1 : ℝ) := by
          have hm : 0 < min δ 1 := lt_min hδpos zero_lt_one
          exact isOpen_Iio.mem_nhds (by change (-1 : ℝ) < -1 + min δ 1; linarith only [hm])
        rw [Filter.mem_map]
        filter_upwards [prod_mem_nhds hK_real hρ_nhds] with q hq
        rcases hq with ⟨hqt, hqρ⟩
        have hqρ' : q.2 < -1 + min δ 1 := hqρ
        apply hW₀_sub
        by_cases hqle : q.2 ≤ -1
        · simp only [AN.compactifiedCylinderMap, if_pos hqle]
          exact hK_sub hqt
        · push_neg at hqle
          have hqlt1 : ¬ (1 : ℝ) ≤ q.2 := by
            have : min δ 1 ≤ 1 := min_le_right δ 1
            linarith only [hqρ', this]
          simp only [AN.compactifiedCylinderMap, if_neg (not_le.mpr hqle), if_neg hqlt1]
          have hdist : dist q.2 (-1) < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith only [hqle])]
            have : min δ 1 ≤ δ := min_le_left δ 1
            linarith only [hqρ', this]
          have hmemW := hS (q.2 / (1 - q.2 ^ 2)) (hδ ⟨hdist, hqle⟩) (q.1 : AN.AngleCircle)
          rcases hmemW with ⟨hUmem, _⟩ | ⟨_, hnotK⟩
          · exact hUmem
          · exact absurd hqt hnotK
      · by_cases h4 : ρ₀ = 1
        · subst h4
          rw [ContinuousAt]
          have hval : AN.compactifiedCylinderMap U γ₀ γ₁ (t₀, 1) = γ₁ (t₀ : AN.AngleCircle) := by
            simp only [AN.compactifiedCylinderMap, show ¬ ((1 : ℝ) ≤ -1) by norm_num, ↓reduceIte,
              le_refl]
          rw [hval]
          intro V hV
          obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := mem_nhds_iff.mp hV
          let O_t : Set AN.AngleCircle := γ₁ ⁻¹' W₀
          have hOt_open : IsOpen O_t := hW₀_open.preimage hγ₁
          have ht₀_mem : (t₀ : AN.AngleCircle) ∈ O_t := hW₀_mem
          obtain ⟨K, hK_mem, hK_closed, hK_sub⟩ :=
            exists_mem_nhds_isClosed_subset (hOt_open.mem_nhds ht₀_mem)
          let W : Set (X × AN.AngleCircle) := (W₀ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ)
          have hW_open : IsOpen W := (hW₀_open.prod isOpen_univ).union
            (isOpen_univ.prod hK_closed.isOpen_compl)
          have hW_graph : ∀ t : AN.AngleCircle, (γ₁ t, t) ∈ W := fun t => by
            by_cases ht : t ∈ K
            · exact Or.inl ⟨hK_sub ht, trivial⟩
            · exact Or.inr ⟨trivial, ht⟩
          obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (hpos W hW_open hW_graph)
          have hdiv : Tendsto (fun ρ : ℝ => ρ / (1 - ρ ^ 2)) (𝓝[<] (1 : ℝ)) atTop := by
            have hnum : Tendsto (fun ρ : ℝ => ρ) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
              continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
            have hden : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
              refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
              · have hc : Continuous (fun ρ : ℝ => 1 - ρ ^ 2) :=
                  continuous_const.sub (continuous_id.pow 2)
                have hlim : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
                  have := hc.continuousAt (x := (1 : ℝ)).tendsto
                  simpa using this
                exact hlim.mono_left nhdsWithin_le_nhds
              · have hgt : {ρ : ℝ | -1 < ρ} ∈ 𝓝 (1 : ℝ) :=
                  isOpen_Ioi.mem_nhds (by norm_num)
                filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgt] with ρ hρ1 hρ2
                change 0 < 1 - ρ ^ 2
                have h1' : ρ < 1 := hρ1
                have h2' : -1 < ρ := hρ2
                nlinarith only [h1', h2']
            have hinv : Tendsto (fun ρ : ℝ => (1 - ρ ^ 2)⁻¹) (𝓝[<] (1 : ℝ)) atTop :=
              tendsto_inv_nhdsGT_zero.comp hden
            have hmul : Tendsto (fun ρ : ℝ => ρ * (1 - ρ ^ 2)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
              rw [Filter.tendsto_atTop]
              intro M
              have hhalf : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ), (1 / 2 : ℝ) ≤ ρ :=
                hnum.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
              have hbig : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ), max (2 * M) 0 ≤ (1 - ρ ^ 2)⁻¹ :=
                hinv.eventually (Filter.eventually_ge_atTop (max (2 * M) 0))
              filter_upwards [hhalf, hbig] with ρ h1 h2
              have hM : 2 * M ≤ (1 - ρ ^ 2)⁻¹ := le_trans (le_max_left _ _) h2
              have h0 : 0 ≤ (1 - ρ ^ 2)⁻¹ := le_trans (le_max_right _ _) h2
              nlinarith only [h1, hM, h0]
            simpa only [div_eq_mul_inv] using hmul
          obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
            (hdiv.eventually (Filter.eventually_ge_atTop S))
          have hK_real : (fun t : ℝ => (t : AN.AngleCircle)) ⁻¹' K ∈ 𝓝 t₀ :=
            hcoe.continuousAt.preimage_mem_nhds hK_mem
          have hρ_nhds : {ρ : ℝ | 1 - min δ 1 < ρ} ∈ 𝓝 (1 : ℝ) := by
            have hm : 0 < min δ 1 := lt_min hδpos zero_lt_one
            exact isOpen_Ioi.mem_nhds (by change 1 - min δ 1 < (1 : ℝ); linarith only [hm])
          rw [Filter.mem_map]
          filter_upwards [prod_mem_nhds hK_real hρ_nhds] with q hq
          rcases hq with ⟨hqt, hqρ⟩
          have hqρ' : 1 - min δ 1 < q.2 := hqρ
          apply hW₀_sub
          by_cases hqge : 1 ≤ q.2
          · have hnot : ¬ q.2 ≤ -1 := by linarith only [hqge]
            simp only [AN.compactifiedCylinderMap, if_neg hnot, if_pos hqge]
            exact hK_sub hqt
          · push_neg at hqge
            have hnot : ¬ q.2 ≤ -1 := by
              have : min δ 1 ≤ 1 := min_le_right δ 1
              linarith only [hqρ', this]
            simp only [AN.compactifiedCylinderMap, if_neg hnot, if_neg (not_le.mpr hqge)]
            have hdist : dist q.2 1 < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith only [hqge])]
              have : min δ 1 ≤ δ := min_le_left δ 1
              linarith only [hqρ', this]
            have hmemW := hS (q.2 / (1 - q.2 ^ 2)) (hδ ⟨hdist, hqge⟩) (q.1 : AN.AngleCircle)
            rcases hmemW with ⟨hUmem, _⟩ | ⟨_, hnotK⟩
            · exact hUmem
            · exact absurd hqt hnotK
        · -- Interior `-1 < ρ₀ < 1`
          have hlt1 : -1 < ρ₀ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h3)
          have hlt2 : ρ₀ < 1 := lt_of_le_of_ne (not_lt.mp h2) h4
          have hopen : IsOpen {q : ℝ × ℝ | -1 < q.2 ∧ q.2 < 1} :=
            (isOpen_Ioi.preimage continuous_snd).inter (isOpen_Iio.preimage continuous_snd)
          have hden_ne : 1 - ρ₀ ^ 2 ≠ 0 := by nlinarith only [hlt1, hlt2]
          have hcont : ContinuousAt (fun q : ℝ × ℝ =>
              U ((q.1 : AN.AngleCircle), q.2 / (1 - q.2 ^ 2))) (t₀, ρ₀) :=
            hU.continuousAt.comp
              ((hcoe.comp continuous_fst).continuousAt.prod
                (continuous_snd.continuousAt.div
                  (continuous_const.sub (continuous_snd.pow 2)).continuousAt hden_ne))
          refine hcont.congr ?_
          filter_upwards [hopen.mem_nhds ⟨hlt1, hlt2⟩] with q ⟨hq1, hq2⟩
          simp only [AN.compactifiedCylinderMap, if_neg (not_le.mpr hq1), if_neg (not_le.mpr hq2)]

/-- Angle conversion between `AN.AngleCircle` and `LoopCircle`: `turn (unitCircleToAngle.symm t)`. -/
def angleToLoop : AN.AngleCircle ≃ₜ LoopCircle :=
  ((AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)).trans circleModel)

theorem angleToLoop_mk (t : ℝ) :
    angleToLoop (t : AN.AngleCircle) =
      turn (((t / (2 * Real.pi)) : ℝ) : AN.FloerTime) := by
  rw [turn_real]
  unfold angleToLoop
  rw [Homeomorph.trans_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  congr 2
  field_simp [Real.pi_ne_zero]

theorem turn_symm_angleToLoop (t : AN.AngleCircle) :
    turn.symm (angleToLoop t) = AN.unitCircleToAngle.symm t := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  rw [angleToLoop_mk, Homeomorph.symm_apply_apply]
  symm
  rw [AddEquiv.symm_apply_eq, AN.unitCircleToAngle_mk]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem continuous_unitCircleToAngle_symm : Continuous AN.unitCircleToAngle.symm := by
  have heq : (AN.unitCircleToAngle.symm : AN.AngleCircle → AN.FloerTime) =
      turn.symm ∘ angleToLoop := funext fun t => (turn_symm_angleToLoop t).symm
  rw [heq]
  exact turn.symm.continuous.comp angleToLoop.continuous

private lemma norm_conj_complex (z : ℂ) : ‖(starRingEnd ℂ) z‖ = ‖z‖ := by
  rw [Complex.norm_eq_abs, Complex.abs_conj, Complex.norm_eq_abs]

lemma compactSpace_cappingDisk : CompactSpace CappingDisk := by
  have hcomp : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    convert isCompact_closedBall (0 : ℂ) 1 using 1
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  exact isCompact_iff_compactSpace.mp hcomp

/-- Continuous sphere map `stdCappedSphere` glued from `E₀` on `B⁻`,
`AN.compactifiedCylinderMap U γ₀ γ₁` on `A`, and `E₁` on `B⁺`. -/
def stdCappedSphereFun {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z))) : AN.RiemannSphere → X
  | OnePoint.infty => E₁.val ⟨0, by simp⟩
  | OnePoint.some z =>
    if h1 : ‖z‖ ≤ Real.exp (-1) then
      E₀.val ⟨(Real.exp 1 : ℂ) * z, by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        exact hmul⟩
    else if h2 : Real.exp 1 ≤ ‖z‖ then
      E₁.val ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
        have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
          norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
        exact h2⟩
    else
      AN.compactifiedCylinderMap U (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t))
        (Complex.arg z, Real.log ‖z‖)

private lemma stdCappedSphereFun_coe {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z))) (z : ℂ) :
    stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (OnePoint.some z) =
      if h1 : ‖z‖ ≤ Real.exp (-1) then
        E₀.val ⟨(Real.exp 1 : ℂ) * z, by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          exact hmul⟩
      else if h2 : Real.exp 1 ≤ ‖z‖ then
        E₁.val ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
          have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
            norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
          exact h2⟩
      else
        AN.compactifiedCylinderMap U (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))
          (Complex.arg z, Real.log ‖z‖) := rfl

private lemma exp_log_mul_arg {z : ℂ} (hz : z ≠ 0) :
    ((Real.exp (Real.log ‖z‖) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) = z := by
  rw [Real.exp_log (norm_pos_iff.mpr hz)]
  exact Complex.abs_mul_exp_arg_mul_I z

private lemma stdCappedSphereFun_annMap {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z)))
    (t ρ : ℝ) (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) :
    stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (annMap (t, ρ)) =
      AN.compactifiedCylinderMap U (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t)) (t, ρ) := by
  let z : ℂ := Complex.exp ((ρ : ℂ) + (t : ℂ) * Complex.I)
  have hnorm : ‖z‖ = Real.exp ρ := by
    dsimp only [z]
    rw [Complex.norm_eq_abs, Complex.abs_exp, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have harg : ((Complex.arg z : ℝ) : AN.AngleCircle) = (t : AN.AngleCircle) := by
    have h1 : AN.Cylinder.coord (AN.Cylinder.ofC z) = z := AN.Cylinder.coord_ofC hz0
    have h2 : AN.Cylinder.coord ((t : AN.AngleCircle), ρ) = z := AN.Cylinder.coord_mk t ρ
    have hinj := AN.Cylinder.coord_injective (h1.trans h2.symm)
    exact congrArg Prod.fst hinj
  change stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (OnePoint.some z) = _
  rw [stdCappedSphereFun_coe]
  split_ifs with h1 h2
  · have hρeq : ρ = -1 := le_antisymm (Real.exp_le_exp.mp (hnorm ▸ h1)) hρ1
    subst hρeq
    have hpt : (⟨(Real.exp 1 : ℂ) * z, by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        exact hmul⟩ : CappingDisk) = boundaryPoint (angleToLoop (t : AN.AngleCircle)) := by
      apply Subtype.ext
      rw [angleToLoop_mk, turn_real]
      change (Real.exp 1 : ℂ) * Complex.exp (((-1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        (Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) : ℂ)
      rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hmul : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp [Real.pi_ne_zero]
      rw [hmul]; push_cast; ring
    have hpt' : E₀.val ⟨(Real.exp 1 : ℂ) * z, _⟩ = E₀.val (boundaryPoint (angleToLoop (t : AN.AngleCircle))) :=
      congrArg E₀.val (Subtype.ext (congrArg Subtype.val hpt))
    rw [hpt', E₀.property]
    change γ₀ (turn.symm (angleToLoop (t : AN.AngleCircle))) = _
    rw [turn_symm_angleToLoop]
    simp only [AN.compactifiedCylinderMap, le_refl, ↓reduceIte]
  · have hρeq : ρ = 1 := le_antisymm hρ2 (Real.exp_le_exp.mp (hnorm ▸ h2))
    subst hρeq
    have hpt_val : (Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹ =
        (boundaryPoint (angleToLoop (t : AN.AngleCircle))).val := by
      rw [angleToLoop_mk, turn_real]
      change (Real.exp 1 : ℂ) * (starRingEnd ℂ (Complex.exp (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))⁻¹ =
        (Circle.exp (2 * Real.pi * (t / (2 * Real.pi))) : ℂ)
      rw [Circle.coe_exp, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_neg, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 1
      have hmul : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp [Real.pi_ne_zero]
      rw [hmul]; push_cast; ring
    have hpt' : ∀ hmem, E₁.val ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, hmem⟩ =
        E₁.val (boundaryPoint (angleToLoop (t : AN.AngleCircle))) :=
      fun _ => congrArg E₁.val (Subtype.ext hpt_val)
    rw [hpt', E₁.property]
    change γ₁ (turn.symm (angleToLoop (t : AN.AngleCircle))) = _
    rw [turn_symm_angleToLoop]
    simp only [AN.compactifiedCylinderMap, show ¬ ((1 : ℝ) ≤ -1) by norm_num, ↓reduceIte, le_refl]
  · have hlog : Real.log ‖z‖ = ρ := by rw [hnorm, Real.log_exp]
    rw [hlog]
    have hlt1 : ¬ ρ ≤ -1 := fun h => h1 (by rw [hnorm]; exact Real.exp_le_exp.mpr h)
    have hlt2 : ¬ 1 ≤ ρ := fun h => h2 (by rw [hnorm]; exact Real.exp_le_exp.mpr h)
    simp only [AN.compactifiedCylinderMap, if_neg hlt1, if_neg hlt2, harg]

theorem stdCappedSphereFun_botMap {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z)))
    (w : CappingDisk) :
    stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (botMap w) = E₀.val w := by
  change stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (OnePoint.some ((Real.exp (-1) : ℂ) * w.val)) = E₀.val w
  have hnorm : ‖(Real.exp (-1) : ℂ) * w.val‖ ≤ Real.exp (-1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-1)).le]
    exact mul_le_of_le_one_right (Real.exp_pos (-1)).le w.property
  rw [stdCappedSphereFun_coe, dif_pos hnorm]
  congr 1; apply Subtype.ext
  change (Real.exp 1 : ℂ) * ((Real.exp (-1) : ℂ) * w.val) = w.val
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

theorem stdCappedSphereFun_topMap {X : Type} [TopologicalSpace X]
    (U : AN.Cylinder → X) (γ₀ γ₁ : AN.FloerTime → X)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z)))
    (w : CappingDisk) :
    stdCappedSphereFun U γ₀ γ₁ E₀ E₁ (topMap w) = E₁.val w := by
  change stdCappedSphereFun U γ₀ γ₁ E₀ E₁
    (AN.RiemannSphere.inv (OnePoint.some ((Real.exp (-1) : ℂ) * (starRingEnd ℂ) w.val))) = E₁.val w
  by_cases hw : w.val = 0
  · have hzero : (Real.exp (-1) : ℂ) * (starRingEnd ℂ) w.val = 0 := by rw [hw, map_zero, mul_zero]
    rw [hzero, AN.RiemannSphere.inv_coe, if_pos rfl]
    change E₁.val ⟨0, by simp⟩ = E₁.val w
    congr 1; exact Subtype.ext hw.symm
  · have hne : (Real.exp (-1) : ℂ) * (starRingEnd ℂ) w.val ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') ((map_ne_zero (starRingEnd ℂ)).mpr hw)
    rw [AN.RiemannSphere.inv_coe, if_neg hne]
    set z : ℂ := ((Real.exp (-1) : ℂ) * (starRingEnd ℂ) w.val)⁻¹
    have hnorm : Real.exp 1 ≤ ‖z‖ := by
      dsimp only [z]
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos (-1)).le,
        norm_conj_complex]
      have hpos : 0 < Real.exp (-1) * ‖w.val‖ := mul_pos (Real.exp_pos (-1)) (norm_pos_iff.mpr hw)
      rw [le_inv_comm₀ (Real.exp_pos 1) hpos, ← Real.exp_neg]
      exact mul_le_of_le_one_right (Real.exp_pos (-1)).le w.property
    have hnot1 : ¬ ‖z‖ ≤ Real.exp (-1) := by
      have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith only [hnorm, this]
    rw [stdCappedSphereFun_coe, dif_neg hnot1, dif_pos hnorm]
    congr 1; apply Subtype.ext
    dsimp only [z]
    rw [map_inv₀, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, inv_inv,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]

theorem continuous_stdCappedSphere {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z))) :
    Continuous (stdCappedSphereFun U γ₀ γ₁ E₀ E₁) := by
  haveI : CompactSpace CappingDisk := compactSpace_cappingDisk
  let Bbot : Set AN.RiemannSphere := Set.range botMap
  let Btop : Set AN.RiemannSphere := Set.range topMap
  let Bann : Set AN.RiemannSphere := annMap '' (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hBbot_c : IsClosed Bbot := by
    rw [show Bbot = botMap '' Set.univ from Set.image_univ.symm]
    exact (isCompact_univ.image botMap.continuous).isClosed
  have hBtop_c : IsClosed Btop := by
    rw [show Btop = topMap '' Set.univ from Set.image_univ.symm]
    exact (isCompact_univ.image topMap.continuous).isClosed
  have hBann_c : IsClosed Bann :=
    ((isCompact_Icc.prod isCompact_Icc).image continuous_annMap).isClosed
  have hcov : Bbot ∪ (Bann ∪ Btop) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    induction x using OnePoint.rec with
    | infty =>
      right; right
      refine ⟨⟨0, by simp⟩, ?_⟩
      change AN.RiemannSphere.inv (OnePoint.some _) = OnePoint.infty
      simp [AN.RiemannSphere.inv_coe]
    | coe z =>
      by_cases h1 : ‖z‖ ≤ Real.exp (-1)
      · left
        refine ⟨⟨(Real.exp 1 : ℂ) * z, by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le]
          have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this⟩, ?_⟩
        change OnePoint.some ((Real.exp (-1) : ℂ) * ((Real.exp 1 : ℂ) * z)) = OnePoint.some z
        congr 1
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          Complex.ofReal_one, one_mul]
      · by_cases h2 : Real.exp 1 ≤ ‖z‖
        · right; right
          have hz0 : z ≠ 0 := by
            intro h; rw [h, norm_zero] at h2; linarith only [h2, Real.exp_pos 1]
          refine ⟨⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
            have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
              norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
            exact h2⟩, ?_⟩
          change AN.RiemannSphere.inv (OnePoint.some _) = OnePoint.some z
          have hsimp : (Real.exp (-1) : ℂ) * (starRingEnd ℂ) ((Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹) = z⁻¹ := by
            rw [map_mul, Complex.conj_ofReal, map_inv₀, starRingEnd_self_apply,
              ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
              Complex.ofReal_one, one_mul]
          rw [hsimp, AN.RiemannSphere.inv_coe, if_neg (inv_ne_zero hz0), inv_inv]
        · right; left
          push_neg at h1 h2
          have hz0 : z ≠ 0 := by
            intro h; rw [h, norm_zero] at h1; linarith only [h1, Real.exp_pos (-1)]
          let ρ : ℝ := Real.log ‖z‖
          have hρ1 : -1 ≤ ρ := (Real.le_log_iff_exp_le (norm_pos_iff.mpr hz0)).mpr h1.le
          have hρ2 : ρ ≤ 1 := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz0)).mpr h2.le
          let t : ℝ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
          have ht0 : 0 ≤ t := by
            dsimp only [t]; split_ifs with h
            · exact h
            · have := Complex.neg_pi_lt_arg z; linarith only [this, Real.pi_pos]
          have ht2 : t ≤ 2 * Real.pi := by
            dsimp only [t]; split_ifs with h
            · have := Complex.arg_le_pi z; linarith only [this, Real.pi_pos]
            · push_neg at h; linarith only [h]
          refine ⟨(t, ρ), ⟨⟨ht0, ht2⟩, ⟨hρ1, hρ2⟩⟩, ?_⟩
          have hteq : annMap (t, ρ) = annMap (Complex.arg z, ρ) := by
            dsimp only [t]; split_ifs
            · rfl
            · exact annMap_add_two_pi (Complex.arg z) ρ
          rw [hteq]
          unfold annMap
          congr 1
          rw [Complex.exp_add, ← Complex.ofReal_exp]
          exact exp_log_mul_arg hz0
  have hcomp_cont : Continuous (AN.compactifiedCylinderMap U
      (fun t => γ₀ (AN.unitCircleToAngle.symm t))
      (fun t => γ₁ (AN.unitCircleToAngle.symm t))) :=
    continuous_compactifiedCylinderMap hU
      (hγ₀.comp continuous_unitCircleToAngle_symm)
      (hγ₁.comp continuous_unitCircleToAngle_symm) hneg hpos
  -- Continuity on each of the three closed pieces via compactness
  have hcont_bot : ContinuousOn (stdCappedSphereFun U γ₀ γ₁ E₀ E₁) Bbot := by
    have hq : IsClosedMap botMap := botMap.continuous.isClosedMap
    rw [continuousOn_iff_continuous_restrict]
    have hsurj : Function.Surjective (fun w : CappingDisk => (⟨botMap w, ⟨w, rfl⟩⟩ : Bbot)) := by
      rintro ⟨_, w, rfl⟩; exact ⟨w, rfl⟩
    have hcl : IsClosedMap (fun w : CappingDisk => (⟨botMap w, ⟨w, rfl⟩⟩ : Bbot)) := by
      intro s hs
      rw [isClosed_induced_iff]
      refine ⟨botMap '' s, hq s hs, ?_⟩
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨w, hw, heq⟩ => ⟨w, hw, Subtype.ext heq⟩,
        fun ⟨w, hw, heq⟩ => ⟨w, hw, congrArg Subtype.val heq⟩⟩
    have hquot : Topology.IsQuotientMap (fun w : CappingDisk => (⟨botMap w, ⟨w, rfl⟩⟩ : Bbot)) :=
      hcl.isQuotientMap (botMap.continuous.subtype_mk _) hsurj
    rw [hquot.continuous_iff]
    have heq : (Bbot.restrict (stdCappedSphereFun U γ₀ γ₁ E₀ E₁)) ∘
        (fun w : CappingDisk => (⟨botMap w, ⟨w, rfl⟩⟩ : Bbot)) = E₀.val := by
      funext w; exact stdCappedSphereFun_botMap U γ₀ γ₁ E₀ E₁ w
    rw [heq]; exact E₀.val.continuous
  have hcont_top : ContinuousOn (stdCappedSphereFun U γ₀ γ₁ E₀ E₁) Btop := by
    have hq : IsClosedMap topMap := topMap.continuous.isClosedMap
    rw [continuousOn_iff_continuous_restrict]
    have hsurj : Function.Surjective (fun w : CappingDisk => (⟨topMap w, ⟨w, rfl⟩⟩ : Btop)) := by
      rintro ⟨_, w, rfl⟩; exact ⟨w, rfl⟩
    have hcl : IsClosedMap (fun w : CappingDisk => (⟨topMap w, ⟨w, rfl⟩⟩ : Btop)) := by
      intro s hs
      rw [isClosed_induced_iff]
      refine ⟨topMap '' s, hq s hs, ?_⟩
      ext ⟨y, hy⟩
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨w, hw, heq⟩ => ⟨w, hw, Subtype.ext heq⟩,
        fun ⟨w, hw, heq⟩ => ⟨w, hw, congrArg Subtype.val heq⟩⟩
    have hquot : Topology.IsQuotientMap (fun w : CappingDisk => (⟨topMap w, ⟨w, rfl⟩⟩ : Btop)) :=
      hcl.isQuotientMap (topMap.continuous.subtype_mk _) hsurj
    rw [hquot.continuous_iff]
    have heq : (Btop.restrict (stdCappedSphereFun U γ₀ γ₁ E₀ E₁)) ∘
        (fun w : CappingDisk => (⟨topMap w, ⟨w, rfl⟩⟩ : Btop)) = E₁.val := by
      funext w; exact stdCappedSphereFun_topMap U γ₀ γ₁ E₀ E₁ w
    rw [heq]; exact E₁.val.continuous
  have hcont_ann : ContinuousOn (stdCappedSphereFun U γ₀ γ₁ E₀ E₁) Bann := by
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (-1 : ℝ) 1
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    let p : K → Bann := fun q => ⟨annMap q.1, ⟨q.1, q.2, rfl⟩⟩
    have hp_cont : Continuous p := (continuous_annMap.comp continuous_subtype_val).subtype_mk _
    have hp_surj : Function.Surjective p := by rintro ⟨_, q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩
    have hquot : Topology.IsQuotientMap p := hp_cont.isClosedMap.isQuotientMap hp_cont hp_surj
    rw [continuousOn_iff_continuous_restrict, hquot.continuous_iff]
    have heq : (Bann.restrict (stdCappedSphereFun U γ₀ γ₁ E₀ E₁)) ∘ p =
        fun q : K => AN.compactifiedCylinderMap U
          (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t)) q.1 := by
      funext ⟨⟨t, ρ⟩, _, hρ⟩
      exact stdCappedSphereFun_annMap U γ₀ γ₁ E₀ E₁ t ρ hρ.1 hρ.2
    rw [heq]
    exact hcomp_cont.comp continuous_subtype_val
  refine continuous_of_isClosed_union hBbot_c (hBann_c.union hBtop_c) hcov hcont_bot ?_
  have h2 : ContinuousOn (stdCappedSphereFun U γ₀ γ₁ E₀ E₁) (Bann ∪ Btop) := by
    rw [continuousOn_iff_continuous_restrict]
    let A' : Set ↥(Bann ∪ Btop) := {x | x.1 ∈ Bann}
    let B' : Set ↥(Bann ∪ Btop) := {x | x.1 ∈ Btop}
    refine continuous_of_isClosed_union (hBann_c.preimage continuous_subtype_val)
      (hBtop_c.preimage continuous_subtype_val) ?_ ?_ ?_
    · ext ⟨x, hx⟩; simpa [A', B'] using hx
    · exact hcont_ann.comp continuous_subtype_val.continuousOn fun x hx => hx
    · exact hcont_top.comp continuous_subtype_val.continuousOn fun x hx => hx
  exact h2

/-- Packaged continuous capped-cylinder sphere map `C(AN.RiemannSphere, X)`. -/
def stdCappedSphere {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z))) : C(AN.RiemannSphere, X) :=
  ⟨stdCappedSphereFun U γ₀ γ₁ E₀ E₁, continuous_stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁⟩

/-- Universal chain identity for `stdCappedSphere`:
`sphereChain (stdCappedSphere ...) ≡ E₀ + annulusChain(compactifiedCylinderMap) - E₁ (mod boundaries)`. -/
theorem sphereChain_stdCappedSphere {X : Type} [TopologicalSpace X]
    (T : TriangleChart)
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀ : Cap (fun z => γ₀ (turn.symm z)))
    (E₁ : Cap (fun z => γ₁ (turn.symm z))) :
    AN.sphereChain (stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁) -
      ((triangleCap T E₀).chain +
        AN.annulusChain (AN.compactifiedCylinderMap U
          (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))) -
        (triangleCap T E₁).chain) ∈
      AN.FloerCap.boundaries X := by
  have h := sphereChain_sub_decomp_mem_boundaries T (stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁)
  have hbot : (fun q => stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁ (botMap (T.param q))) =
      (triangleCap T E₀).disk := by
    funext q; exact stdCappedSphereFun_botMap U γ₀ γ₁ E₀ E₁ (T.param q)
  have htop : (fun q => stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁ (topMap (T.param q))) =
      (triangleCap T E₁).disk := by
    funext q; exact stdCappedSphereFun_topMap U γ₀ γ₁ E₀ E₁ (T.param q)
  have hann : AN.annulusChain (fun q => stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁ (annMap q)) =
      AN.annulusChain (AN.compactifiedCylinderMap U
        (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t))) := by
    have htri : ∀ a b c : ℝ × ℝ,
        (-1 ≤ a.2 ∧ a.2 ≤ 1) → (-1 ≤ b.2 ∧ b.2 ≤ 1) → (-1 ≤ c.2 ∧ c.2 ≤ 1) →
        AN.triTerm (fun q => stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁ (annMap q)) a b c =
        AN.triTerm (AN.compactifiedCylinderMap U
          (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))) a b c := by
      intro a b c ha hb hc
      unfold AN.triTerm
      congr 2; funext p
      have h0 := p.2.2 0; have h1 := p.2.2 1
      have hle : p.val 0 ≤ p.val 1 := p.2.1 (by decide : (0 : Fin 2) ≤ 1)
      have hρ1 : -1 ≤ (AN.affinePoint a b c p).2 := by
        unfold AN.affinePoint; dsimp only; nlinarith only [ha.1, hb.1, hc.1, h0.1, h1.2, hle]
      have hρ2 : (AN.affinePoint a b c p).2 ≤ 1 := by
        unfold AN.affinePoint; dsimp only; nlinarith only [ha.2, hb.2, hc.2, h0.1, h1.2, hle]
      exact stdCappedSphereFun_annMap U γ₀ γ₁ E₀ E₁
        (AN.affinePoint a b c p).1 (AN.affinePoint a b c p).2 hρ1 hρ2
    unfold AN.annulusChain
    dsimp only
    rw [htri (0, -1) (2 * Real.pi / 3, -1) (0, 1) (by norm_num) (by norm_num) (by norm_num),
      htri (2 * Real.pi / 3, -1) (0, 1) (2 * Real.pi / 3, 1) (by norm_num) (by norm_num) (by norm_num),
      htri (2 * Real.pi / 3, -1) (4 * Real.pi / 3, -1) (2 * Real.pi / 3, 1) (by norm_num) (by norm_num) (by norm_num),
      htri (4 * Real.pi / 3, -1) (2 * Real.pi / 3, 1) (4 * Real.pi / 3, 1) (by norm_num) (by norm_num) (by norm_num),
      htri (2 * Real.pi, -1) (4 * Real.pi / 3, -1) (4 * Real.pi / 3, 1) (by norm_num) (by norm_num) (by norm_num),
      htri (2 * Real.pi, -1) (2 * Real.pi, 1) (4 * Real.pi / 3, 1) (by norm_num) (by norm_num) (by norm_num)]
  rw [hbot, htop, hann] at h
  exact h

/-- Compactified cylinder map viewed on `AN.AngleCircle × ℝ`. -/
def compactifiedCylinderAngle {X : Type} (U : AN.Cylinder → X) (γ₀ γ₁ : AN.AngleCircle → X)
    (p : AN.AngleCircle × ℝ) : X :=
  if p.2 ≤ -1 then γ₀ p.1
  else if 1 ≤ p.2 then γ₁ p.1
  else U (p.1, p.2 / (1 - p.2 ^ 2))

theorem continuous_compactifiedCylinderAngle {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.AngleCircle → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U γ₀ atBot)
    (hpos : AN.TendstoLoopUniformly U γ₁ atTop) :
    Continuous (compactifiedCylinderAngle U γ₀ γ₁) := by
  have hcomp := continuous_compactifiedCylinderMap hU hγ₀ hγ₁ hneg hpos
  let π : ℝ × ℝ → AN.AngleCircle × ℝ := Prod.map (fun t : ℝ => (t : AN.AngleCircle)) id
  have hopen_mk : IsOpenMap (fun t : ℝ => (t : AN.AngleCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have hopen : IsOpenMap π := hopen_mk.prodMap IsOpenMap.id
  have hsurj : Function.Surjective π :=
    QuotientAddGroup.mk_surjective.prodMap Function.surjective_id
  have hquot : Topology.IsQuotientMap π :=
    hopen.isQuotientMap (continuous_quot_mk.prodMap continuous_id) hsurj
  rw [hquot.continuous_iff]
  exact hcomp

/-- `LoopCollar` induced by a compactified cylinder map `U` from `γ₀` to `γ₁`. -/
def cylinderCollar {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop) :
    LoopCollar (fun z => γ₀ (turn.symm z)) (fun z => γ₁ (turn.symm z)) where
  map :=
    ⟨fun p =>
      compactifiedCylinderAngle U
        (fun a => γ₀ (AN.unitCircleToAngle.symm a))
        (fun a => γ₁ (AN.unitCircleToAngle.symm a))
        (angleToLoop.symm p.2, 2 * (p.1 : ℝ) - 1),
      (continuous_compactifiedCylinderAngle hU
        (hγ₀.comp continuous_unitCircleToAngle_symm)
        (hγ₁.comp continuous_unitCircleToAngle_symm) hneg hpos).comp
        ((angleToLoop.symm.continuous.comp continuous_snd).prod_mk
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const))⟩
  at_zero z := by
    change compactifiedCylinderAngle U
      (fun a => γ₀ (AN.unitCircleToAngle.symm a))
      (fun a => γ₁ (AN.unitCircleToAngle.symm a))
      (angleToLoop.symm z, 2 * (0 : ℝ) - 1) = γ₀ (turn.symm z)
    have hle : 2 * (0 : ℝ) - 1 ≤ -1 := by norm_num
    simp only [compactifiedCylinderAngle, if_pos hle]
    rw [← turn_symm_angleToLoop (angleToLoop.symm z), Homeomorph.apply_symm_apply]
  at_one z := by
    change compactifiedCylinderAngle U
      (fun a => γ₀ (AN.unitCircleToAngle.symm a))
      (fun a => γ₁ (AN.unitCircleToAngle.symm a))
      (angleToLoop.symm z, 2 * (1 : ℝ) - 1) = γ₁ (turn.symm z)
    have hnot : ¬ (2 * (1 : ℝ) - 1 ≤ -1) := by norm_num
    have hge : 1 ≤ 2 * (1 : ℝ) - 1 := by norm_num
    simp only [compactifiedCylinderAngle, if_neg hnot, if_pos hge]
    rw [← turn_symm_angleToLoop (angleToLoop.symm z), Homeomorph.apply_symm_apply]

/-- Folding map `AN.RiemannSphere → CappingDisk` collapsing `B⁻ ∪ A` onto `B⁺` so that
`stdCappedSphere ... E₀ (extendCap (cylinderCollar ...) E₀)` factors through `CappingDisk`. -/
private def foldToDiskFun : AN.RiemannSphere → CappingDisk
  | OnePoint.infty => ⟨0, by simp⟩
  | OnePoint.some z =>
    if h1 : ‖z‖ ≤ Real.exp (-1) then
      ⟨((Real.exp 1 / 2 : ℝ) : ℂ) * z, by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp 1 / 2)]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith only [hmul]⟩
    else if h2 : Real.exp 1 ≤ ‖z‖ then
      ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
        have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
          norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
        exact h2⟩
    else
      ⟨(((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z, by
        push_neg at h1 h2
        have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos (-1)) h1
        have hlog1 : -1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hzpos).mpr h1.le
        have hlog2 : Real.log ‖z‖ ≤ 1 := (Real.log_le_iff_le_exp hzpos).mpr h2.le
        have hnum : 0 ≤ 3 + Real.log ‖z‖ := by linarith only [hlog1]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum (by positivity))]
        have heq : (3 + Real.log ‖z‖) / (4 * ‖z‖) * ‖z‖ = (3 + Real.log ‖z‖) / 4 := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hzpos.ne']
        rw [heq]
        linarith only [hlog2]⟩

private lemma foldToDiskFun_coe (z : ℂ) :
    foldToDiskFun (OnePoint.some z) =
      if h1 : ‖z‖ ≤ Real.exp (-1) then
        ⟨((Real.exp 1 / 2 : ℝ) : ℂ) * z, by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp 1 / 2)]
          have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
          linarith only [hmul]⟩
      else if h2 : Real.exp 1 ≤ ‖z‖ then
        ⟨(Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹, by
          have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) h2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos 1).le,
            norm_inv, norm_conj_complex, mul_inv_le_iff₀ hzpos, one_mul]
          exact h2⟩
      else
        ⟨(((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z, by
          push_neg at h1 h2
          have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos (-1)) h1
          have hlog1 : -1 ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hzpos).mpr h1.le
          have hlog2 : Real.log ‖z‖ ≤ 1 := (Real.log_le_iff_le_exp hzpos).mpr h2.le
          have hnum : 0 ≤ 3 + Real.log ‖z‖ := by linarith only [hlog1]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum (by positivity))]
          have heq : (3 + Real.log ‖z‖) / (4 * ‖z‖) * ‖z‖ = (3 + Real.log ‖z‖) / 4 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hzpos.ne']
          rw [heq]
          linarith only [hlog2]⟩ := rfl

private lemma continuous_foldToDiskFun : Continuous foldToDiskFun := by
  let f : AN.RiemannSphere → ℂ := fun x => (foldToDiskFun x).val
  suffices hf : Continuous f from hf.subtype_mk _
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt]
    have hval : f OnePoint.infty = 0 := rfl
    rw [hval, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.Eventually, OnePoint.nhds_infty_eq, Filter.mem_sup, Filter.mem_map,
      coclosedCompact_eq_cocompact, Filter.mem_cocompact]
    let R : ℝ := max (Real.exp 1) (Real.exp 1 / ε + 1)
    refine ⟨⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun z hz => ?_⟩, ?_⟩
    · rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hR1 : Real.exp 1 ≤ R := le_max_left _ _
      have hR2 : Real.exp 1 / ε + 1 ≤ R := le_max_right _ _
      have hz_ge : Real.exp 1 ≤ ‖z‖ := le_trans hR1 hz.le
      have hnot1 : ¬ ‖z‖ ≤ Real.exp (-1) := by
        have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
        linarith only [hz_ge, this]
      have hfval : f (OnePoint.some z) = (Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹ := by
        change (foldToDiskFun (OnePoint.some z)).val = _
        rw [foldToDiskFun_coe, dif_neg hnot1, dif_pos hz_ge]
      change dist (f (OnePoint.some z)) 0 < ε
      rw [hfval, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos 1).le, norm_inv, norm_conj_complex]
      have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (Real.exp_pos 1) hz_ge
      rw [← div_eq_mul_inv, div_lt_iff₀ hzpos]
      have h1 : Real.exp 1 / ε < ‖z‖ := by linarith only [hz, hR2]
      exact (div_lt_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _)
    · change dist (f OnePoint.infty) 0 < ε
      rw [hval, dist_self]; exact hε
  | coe z₀ =>
    rw [OnePoint.continuousAt_coe]
    have hcont_c : Continuous (fun z : ℂ => f (OnePoint.some z)) := by
      let g1 : ℂ → ℂ := fun z => ((Real.exp 1 / 2 : ℝ) : ℂ) * z
      let g2 : ℂ → ℂ := fun z => (Real.exp 1 : ℂ) * (starRingEnd ℂ z)⁻¹
      let g3 : ℂ → ℂ := fun z => (((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z
      let hfun : ℂ → ℂ := fun z => if ‖z‖ ≤ Real.exp (-1) then g1 z
        else if Real.exp 1 ≤ ‖z‖ then g2 z else g3 z
      have hg : (fun z : ℂ => f (OnePoint.some z)) = hfun := by
        funext z; change (foldToDiskFun (OnePoint.some z)).val = hfun z
        rw [foldToDiskFun_coe]; dsimp only [hfun]; split_ifs <;> rfl
      rw [hg]
      have hA : IsClosed {z : ℂ | ‖z‖ ≤ Real.exp (-1)} :=
        isClosed_le continuous_norm continuous_const
      have hB : IsClosed {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} :=
        (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
      have hC : IsClosed {z : ℂ | Real.exp 1 ≤ ‖z‖} :=
        isClosed_le continuous_const continuous_norm
      have hcov : {z : ℂ | ‖z‖ ≤ Real.exp (-1)} ∪
          ({z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} ∪
            {z : ℂ | Real.exp 1 ≤ ‖z‖}) = Set.univ := by
        ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        by_cases h1 : ‖z‖ ≤ Real.exp (-1)
        · exact Or.inl h1
        · by_cases h2 : ‖z‖ ≤ Real.exp 1
          · exact Or.inr (Or.inl ⟨(not_le.mp h1).le, h2⟩)
          · exact Or.inr (Or.inr (not_le.mp h2).le)
      refine continuous_of_isClosed_union hA (hB.union hC) hcov ?_ ?_
      · exact (continuous_const.mul continuous_id).continuousOn.congr fun z hz => by
          have hz' : ‖z‖ ≤ Real.exp (-1) := hz
          dsimp only [hfun, g1]; rw [if_pos hz']; rfl
      · have hB_cont : ContinuousOn hfun {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} := by
          have hg3_on : ContinuousOn g3 {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1} := by
            have hne : ∀ z ∈ {z : ℂ | Real.exp (-1) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp 1}, ‖z‖ ≠ 0 :=
              fun z hz => (lt_of_lt_of_le (Real.exp_pos (-1)) hz.1).ne'
            refine (Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)).mul
              continuousOn_id
            refine (continuousOn_const.add (Real.continuousOn_log.comp continuous_norm.continuousOn
              fun z hz => hne z hz)).div (continuousOn_const.mul continuous_norm.continuousOn) ?_
            intro z hz; exact mul_ne_zero (by norm_num) (hne z hz)
          refine hg3_on.congr fun z hz => ?_
          dsimp only [hfun]
          by_cases h1 : ‖z‖ ≤ Real.exp (-1)
          · have hnorm : ‖z‖ = Real.exp (-1) := le_antisymm h1 hz.1
            rw [if_pos h1]
            dsimp only [g1, g3]
            rw [hnorm, Real.log_exp]
            congr 1; congr 1
            have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            field_simp [(Real.exp_pos (-1)).ne']
            linarith only [this]
          · by_cases h2 : Real.exp 1 ≤ ‖z‖
            · have hnorm : ‖z‖ = Real.exp 1 := le_antisymm hz.2 h2
              rw [if_neg h1, if_pos h2]
              dsimp only [g2, g3]
              rw [hnorm, Real.log_exp]
              have hmul_conj : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_abs, Complex.norm_eq_abs]; norm_cast
              have hconj_ne : starRingEnd ℂ z ≠ 0 :=
                (map_ne_zero (starRingEnd ℂ)).mpr (norm_pos_iff.mp (hnorm ▸ Real.exp_pos 1))
              have hinv_eq : (starRingEnd ℂ z)⁻¹ = z / ((Real.exp 1 : ℂ) ^ 2) := by
                rw [eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'))]
                have h2' : (Real.exp 1 : ℂ) ^ 2 = z * starRingEnd ℂ z := by
                  rw [hmul_conj, hnorm]
                rw [h2', mul_left_comm, inv_mul_cancel₀ hconj_ne, mul_one]
              rw [hinv_eq]
              have he_ne : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
              push_cast
              field_simp [he_ne]
              ring
            · rw [if_neg h1, if_neg h2]
        have hC_cont : ContinuousOn hfun {z : ℂ | Real.exp 1 ≤ ‖z‖} := by
          have hg2_on : ContinuousOn g2 {z : ℂ | Real.exp 1 ≤ ‖z‖} := by
            refine continuousOn_const.mul (Complex.continuous_conj.continuousOn.inv₀ ?_)
            intro z hz
            exact (map_ne_zero (starRingEnd ℂ)).mpr (norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos 1) hz))
          refine hg2_on.congr fun z hz => ?_
          have hz' : Real.exp 1 ≤ ‖z‖ := hz
          have hnot1 : ¬ ‖z‖ ≤ Real.exp (-1) := by
            have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
            linarith only [hz', this]
          dsimp only [hfun]; rw [if_neg hnot1, if_pos hz']
        rw [continuousOn_iff_continuous_restrict]
        refine continuous_of_isClosed_union (hB.preimage continuous_subtype_val)
          (hC.preimage continuous_subtype_val) ?_ ?_ ?_
        · ext ⟨z, hz⟩
          change (z ∈ {w : ℂ | Real.exp (-1) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp 1} ∨
            z ∈ {w : ℂ | Real.exp 1 ≤ ‖w‖}) ↔ True
          exact ⟨fun _ => trivial, fun _ => hz⟩
        · exact hB_cont.comp continuous_subtype_val.continuousOn fun x hx => hx
        · exact hC_cont.comp continuous_subtype_val.continuousOn fun x hx => hx
    exact hcont_c.continuousAt

private def foldToDisk : C(AN.RiemannSphere, CappingDisk) :=
  ⟨foldToDiskFun, continuous_foldToDiskFun⟩

private lemma stdCappedSphere_extendCap_eq {X : Type} [TopologicalSpace X]
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀ : Cap (fun z => γ₀ (turn.symm z))) :
    let H := cylinderCollar hU hγ₀ hγ₁ hneg hpos
    stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ (extendCap H E₀) =
      (extendCap H E₀).val.comp foldToDisk := by
  intro H
  refine ContinuousMap.ext fun x => ?_
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change stdCappedSphereFun U γ₀ γ₁ E₀ (extendCap H E₀) (OnePoint.some z) =
      (extendCap H E₀).val (foldToDiskFun (OnePoint.some z))
    rw [stdCappedSphereFun_coe, foldToDiskFun_coe]
    by_cases h1 : ‖z‖ ≤ Real.exp (-1)
    · -- Bottom disk `‖z‖ ≤ e⁻¹`
      rw [dif_pos h1, dif_pos h1]
      have hnorm : ‖((Real.exp 1 / 2 : ℝ) : ℂ) * z‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ Real.exp 1 / 2)]
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith only [hmul]
      let w : CappingDisk := ⟨((Real.exp 1 / 2 : ℝ) : ℂ) * z, le_trans hnorm (by norm_num)⟩
      have hext : (extendCap H E₀).val w = E₀.val (doubleClamp w) := by
        change extendCapFun H E₀ w = _
        unfold extendCapFun
        exact if_pos hnorm
      have hval_eq : (extendCap H E₀).val ⟨((Real.exp 1 / 2 : ℝ) : ℂ) * z, _⟩ =
          E₀.val (doubleClamp w) := hext
      rw [hval_eq]
      congr 1; apply Subtype.ext
      have hdc : (doubleClamp w).val = (2 : ℂ) * w.val := doubleClamp_of_le_half hnorm
      rw [hdc]
      change (Real.exp 1 : ℂ) * z = (2 : ℂ) * (((Real.exp 1 / 2 : ℝ) : ℂ) * z)
      push_cast; ring
    · by_cases h2 : Real.exp 1 ≤ ‖z‖
      · -- Top disk `‖z‖ ≥ e¹`
        rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      · -- Middle annulus `e⁻¹ < ‖z‖ < e¹`
        rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
        push_neg at h1 h2
        have hzpos : 0 < ‖z‖ := lt_trans (Real.exp_pos (-1)) h1
        have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
        have hlog1 : -1 < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzpos).mpr h1
        have hlog2 : Real.log ‖z‖ < 1 := (Real.log_lt_iff_lt_exp hzpos).mpr h2
        let w : CappingDisk := ⟨(((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z, by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith only [hlog1]) (by positivity))]
          have heq : (3 + Real.log ‖z‖) / (4 * ‖z‖) * ‖z‖ = (3 + Real.log ‖z‖) / 4 := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hzpos.ne']
          rw [heq]; linarith only [hlog2]⟩
        have hwnorm : ‖w.val‖ = (3 + Real.log ‖z‖) / 4 := by
          change ‖(((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z‖ = _
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith only [hlog1]) (by positivity))]
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hzpos.ne']
        have hw_gt : ¬ ‖w.val‖ ≤ 1 / 2 := by rw [hwnorm]; linarith only [hlog1]
        have hw_le : ‖w.val‖ ≤ 1 := by rw [hwnorm]; linarith only [hlog2]
        have harg_eq : (angleToLoop.symm (radialDir w)) = (Complex.arg z : AN.AngleCircle) := by
          apply angleToLoop.injective
          rw [Homeomorph.apply_symm_apply]
          apply Subtype.ext
          have hwpos : 0 < ‖w.val‖ := by rw [hwnorm]; linarith only [hlog1]
          have hrad : (radialDir w).val = z / (‖z‖ : ℂ) := by
            have h1' : (radialDir w).val = (‖w.val‖ : ℂ)⁻¹ * w.val := by
              rw [radialDir_of_pos hwpos]; push_cast; rw [one_div]
            rw [h1', hwnorm]
            change (((3 + Real.log ‖z‖) / 4 : ℝ) : ℂ)⁻¹ *
              ((((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z) = z / (‖z‖ : ℂ)
            have hscalar : ((3 + Real.log ‖z‖) / 4)⁻¹ * ((3 + Real.log ‖z‖) / (4 * ‖z‖)) = ‖z‖⁻¹ := by
              have h3 : 3 + Real.log ‖z‖ ≠ 0 := by linarith only [hlog1]
              have hr : ‖z‖ ≠ 0 := hzpos.ne'
              generalize ‖z‖ = r at h3 hr ⊢
              field_simp [h3, hr]
            rw [← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul, hscalar,
              Complex.ofReal_inv, div_eq_inv_mul]
          rw [hrad, angleToLoop_mk, turn_real]
          change z / (‖z‖ : ℂ) = (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))) : ℂ)
          rw [Circle.coe_exp]
          have hmul : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
            field_simp [Real.pi_ne_zero]
          rw [hmul, div_eq_iff (Complex.ofReal_ne_zero.mpr hzpos.ne')]
          symm
          simpa only [Complex.norm_eq_abs, mul_comm] using Complex.abs_mul_exp_arg_mul_I z
        have hout : (outerParam ‖w.val‖ : ℝ) = (1 + Real.log ‖z‖) / 2 := by
          rw [outerParam_of_mem (not_le.mp hw_gt).le hw_le, hwnorm]; ring
        have h2out : 2 * (outerParam ‖w.val‖ : ℝ) - 1 = Real.log ‖z‖ := by rw [hout]; ring
        have hext : (extendCap H E₀).val w = H.map (outerParam ‖w.val‖, radialDir w) := by
          change extendCapFun H E₀ w = _
          unfold extendCapFun
          exact if_neg hw_gt
        have hval_eq : (extendCap H E₀).val ⟨(((3 + Real.log ‖z‖) / (4 * ‖z‖) : ℝ) : ℂ) * z, _⟩ =
            H.map (outerParam ‖w.val‖, radialDir w) := hext
        rw [hval_eq]
        change AN.compactifiedCylinderMap U (fun t => γ₀ (AN.unitCircleToAngle.symm t))
            (fun t => γ₁ (AN.unitCircleToAngle.symm t)) (Complex.arg z, Real.log ‖z‖) =
          compactifiedCylinderAngle U (fun a => γ₀ (AN.unitCircleToAngle.symm a))
            (fun a => γ₁ (AN.unitCircleToAngle.symm a))
            (angleToLoop.symm (radialDir w), 2 * (outerParam ‖w.val‖ : ℝ) - 1)
        rw [harg_eq, h2out]
        rfl

/-- Homology law for `CapOps.extendCap` along a compactified Floer cylinder:
`extendCap (cylinderCollar U) E₀ - E₀ - annulusChain(compactifiedCylinderMap U) ∈ boundaries`. -/
theorem extendCap_annulus_homology {X : Type} [TopologicalSpace X]
    (T : TriangleChart)
    {U : AN.Cylinder → X} {γ₀ γ₁ : AN.FloerTime → X}
    (hU : Continuous U) (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hneg : AN.TendstoLoopUniformly U (fun t => γ₀ (AN.unitCircleToAngle.symm t)) atBot)
    (hpos : AN.TendstoLoopUniformly U (fun t => γ₁ (AN.unitCircleToAngle.symm t)) atTop)
    (E₀ : Cap (fun z => γ₀ (turn.symm z))) :
    let E₁ := extendCap (cylinderCollar hU hγ₀ hγ₁ hneg hpos) E₀
    (triangleCap T E₁).chain - (triangleCap T E₀).chain -
      AN.annulusChain (AN.compactifiedCylinderMap U
        (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t))) ∈
      AN.FloerCap.boundaries X := by
  intro E₁
  let g := stdCappedSphere hU hγ₀ hγ₁ hneg hpos E₀ E₁
  have hhom : ContinuousMap.Homotopic g (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)) := by
    rw [show g = E₁.val.comp foldToDisk from stdCappedSphere_extendCap_eq hU hγ₀ hγ₁ hneg hpos E₀]
    let shrinkMem : ∀ p : unitInterval × CappingDisk,
        ‖Complex.ofReal (1 - (p.1 : ℝ)) * p.2.val‖ ≤ 1 := fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2)]
      exact mul_le_one₀ (by linarith only [p.1.2.1]) (norm_nonneg _) p.2.property
    let shrink : C(unitInterval × CappingDisk, CappingDisk) :=
      ⟨fun p => ⟨Complex.ofReal (1 - (p.1 : ℝ)) * p.2.val, shrinkMem p⟩,
        Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp
              (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
            (continuous_subtype_val.comp continuous_snd)) shrinkMem⟩
    refine ⟨{
      toFun := fun p => E₁.val (shrink (p.1, foldToDisk p.2))
      continuous_toFun := E₁.val.continuous.comp
        (shrink.continuous.comp (continuous_fst.prod_mk (foldToDisk.continuous.comp continuous_snd)))
      map_zero_left := fun x => by
        change E₁.val (shrink (0, foldToDisk x)) = E₁.val (foldToDisk x)
        congr 1; apply Subtype.ext
        change Complex.ofReal (1 - (0 : ℝ)) * (foldToDisk x).val = (foldToDisk x).val
        rw [sub_zero, Complex.ofReal_one, one_mul]
      map_one_left := fun x => by
        change E₁.val (shrink (1, foldToDisk x)) = E₁.val ⟨0, by simp⟩
        congr 1; apply Subtype.ext
        change Complex.ofReal (1 - (1 : ℝ)) * (foldToDisk x).val = 0
        rw [sub_self, Complex.ofReal_zero, zero_mul] }⟩
  have hpush0 : homologyMap g 2 sphereFundClass = 0 := by
    rw [ClassHomotopy.Basic.proved hhom]
    change relClass (pushChain (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)) 2
        sphereParamCycle) _ = 0
    have hzero : pushChain (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)) 2
        sphereParamCycle = 0 := by
      unfold sphereParamCycle
      rw [map_sub, pushChain_single, pushChain_single]
      have heq : (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)).comp sphereParamSimplex =
          (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)).comp (constInftySimplex 2) :=
        ContinuousMap.ext fun _ => rfl
      rw [heq, sub_self]
    change Submodule.Quotient.mk
        (p := (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype)
        ⟨pushChain (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)) 2 sphereParamCycle,
          pushChain_relCycles _ (fun _ h => h.elim) 2 sphereParamCycle_mem_cycles⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change pushChain (ContinuousMap.const AN.RiemannSphere (E₁.val ⟨0, by simp⟩)) 2 sphereParamCycle ∈
      relBoundaries (∅ : Set X) 2
    rw [hzero]
    exact Submodule.zero_mem _
  have hg_bdry : AN.sphereChain g ∈ AN.FloerCap.boundaries X := by
    rw [← chainToFloer_push_sphereParamCycle g, ← mem_relBoundaries_iff_mem_floerBoundaries]
    have hq : (⟨pushChain g 2 sphereParamCycle,
        pushChain_relCycles g (fun _ h => h.elim) 2 sphereParamCycle_mem_cycles⟩ :
        relCycles (∅ : Set X) 2) ∈
        (relBoundaries (∅ : Set X) 2).comap (relCycles (∅ : Set X) 2).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp hpush0
    exact hq
  have hdecomp := sphereChain_stdCappedSphere T hU hγ₀ hγ₁ hneg hpos E₀ E₁
  have hsub : (triangleCap T E₁).chain - (triangleCap T E₀).chain -
      AN.annulusChain (AN.compactifiedCylinderMap U
        (fun t => γ₀ (AN.unitCircleToAngle.symm t))
        (fun t => γ₁ (AN.unitCircleToAngle.symm t))) =
      (AN.sphereChain g - ((triangleCap T E₀).chain +
        AN.annulusChain (AN.compactifiedCylinderMap U
          (fun t => γ₀ (AN.unitCircleToAngle.symm t))
          (fun t => γ₁ (AN.unitCircleToAngle.symm t))) -
        (triangleCap T E₁).chain)) - AN.sphereChain g := by
    abel
  rw [hsub]
  exact AddSubgroup.sub_mem _ hdecomp hg_bdry

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
end

