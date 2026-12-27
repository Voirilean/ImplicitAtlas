import Mathlib
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.HA.SmallChains.Main
import ImplicitAtlas.Impl.Full.SA.PullFaces

/-!
Small chains for the closed-cover nerve of an arbitrary finite partition of a topological space
(Pardon, arXiv:1309.2370, (5.0.1)–(5.0.2), A.9.9–11; Hatcher, Proposition 2.21).

The open sets `Wset P x`, obtained by removing the closures of the pieces that miss `x`, cover
`X`, and a simplex contained in one of them is small.  Subdivision and its homotopy preserve small
chains, and on small chains the map to the nerve commutes with the boundary.
-/

noncomputable section
open CategoryTheory
open scoped NNReal

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains

open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {X : Type} [TopologicalSpace X] (P : Pieces X)

local instance (priority := high) partsOrder (Q : Pieces X) : LinearOrder ↥Q.parts := nerveOrder Q

local instance (priority := high) partsDecEq (Q : Pieces X) : DecidableEq ↥Q.parts :=
  (nerveOrder Q).decidableEq

/-! ### The cover -/

/-- The points whose piece has `x` in its closure. -/
def Vset (x : X) : Set X := {y | x ∈ closure (Shadow.label P y).val}

open Classical in
/-- Remove the closures of the pieces missing `x`. -/
def Wset (x : X) : Set X := (⋃ E ∈ P.parts.filter (fun E => x ∉ closure E), closure E)ᶜ

theorem isOpen_Wset (x : X) : IsOpen (Wset P x) :=
  (isClosed_biUnion_finset fun _ _ => isClosed_closure).isOpen_compl

theorem mem_Wset (x : X) : x ∈ Wset P x := by
  classical
  intro h
  obtain ⟨E, hE, hx⟩ := Set.mem_iUnion₂.1 h
  exact (Finset.mem_filter.1 hE).2 hx

theorem Wset_subset (x : X) : Wset P x ⊆ Vset P x := by
  classical
  intro y hy
  by_contra h
  exact hy (Set.mem_iUnion₂.2 ⟨(Shadow.label P y).val,
    Finset.mem_filter.2 ⟨(Shadow.label P y).2, h⟩, subset_closure (P.covers y).choose_spec.2⟩)

theorem Sm_mono (d : ℕ) : Sm ℚ (Wset P) d ≤ Sm ℚ (Vset P) d := by
  refine Submodule.span_mono ?_
  rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
  exact ⟨σ, ⟨k, hk.trans (Wset_subset P k)⟩, rfl⟩

theorem mem_Sm_iff {κ : Type} (U : κ → Set X) (d : ℕ) (c : singularChain ℚ X d) :
    c ∈ Sm ℚ U d ↔
      ∀ σ ∈ (show C(Pt d, X) →₀ ℚ from c).support, ∃ k, Set.range σ ⊆ U k := by
  have h : Sm ℚ U d = (Finsupp.supported ℚ ℚ {σ : C(Pt d, X) | ∃ k, Set.range σ ⊆ U k} :
      Submodule ℚ (C(Pt d, X) →₀ ℚ)) := by
    rw [Finsupp.supported_eq_span_single]
    unfold Sm
    congr 1
    ext y
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ, rfl⟩
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ, hσ, rfl⟩
  rw [h]
  exact Finsupp.mem_supported ℚ _

theorem small_iff (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    Shadow.Small P d a ↔ (singularChainComplex ℚ X).iCycles d a ∈ Sm ℚ (Vset P) d := by
  refine Iff.trans ?_ (mem_Sm_iff (Vset P) d _).symm
  refine forall₂_congr fun σ _ => exists_congr fun x => ?_
  exact (Set.range_subset_iff (f := ⇑σ) (s := Vset P x)).symm

theorem small_zero (a : (singularChainComplex ℚ X).cycles 0) : Shadow.Small P 0 a := by
  intro σ _
  refine ⟨σ (Shadow.vertex 0 0), fun t => ?_⟩
  rw [pt0_ext t (Shadow.vertex 0 0)]
  exact subset_closure (P.covers _).choose_spec.2

/-! ### The map to the nerve -/

/-- `Shadow.nerveImage` on all chains. -/
def nu (d : ℕ) : singularChain ℚ X d →ₗ[ℚ] NerveGroup ℚ P d :=
  Finsupp.linearCombination ℚ (fun σ : C(Pt d, X) => Shadow.simplexImage P d σ)

theorem nu_single (d : ℕ) (σ : C(Pt d, X)) :
    nu P d (single ℚ σ 1) = Shadow.simplexImage P d σ :=
  (Finsupp.linearCombination_single (v := fun σ : C(Pt d, X) => Shadow.simplexImage P d σ)
    ℚ 1 σ).trans (one_smul _ _)

/-- The labels of the vertices of a singular simplex. -/
def lab (d : ℕ) (σ : C(Pt d, X)) : Fin (d+1) → ↥P.parts :=
  fun i => Shadow.label P (σ (Shadow.vertex d i))

open Classical in
theorem simplexImage_eq (d : ℕ) (σ : C(Pt d, X)) :
    Shadow.simplexImage P d σ =
      if h : (Finset.univ.image (lab P d σ)).card = d+1 ∧
          ∃ x : X, ∀ E ∈ Finset.univ.image (lab P d σ), x ∈ closure E.val then
        Finsupp.single (⟨_, h⟩ : nerveFaces P d) (pullSign (lab P d σ) Finset.univ : ℚ)
      else 0 := by
  unfold Shadow.simplexImage
  dsimp only
  unfold lab
  convert rfl

theorem simplexImage_apply (d : ℕ) (σ : C(Pt d, X)) (U : nerveFaces P d) :
    Shadow.simplexImage P d σ U =
      if Finset.univ.image (lab P d σ) = U.val then
        (pullSign (lab P d σ) Finset.univ : ℚ) else 0 := by
  classical
  letI : DecidableEq (nerveFaces P d) := Classical.typeDecidableEq _
  rw [simplexImage_eq]
  by_cases hU : Finset.univ.image (lab P d σ) = U.val
  · have h : (Finset.univ.image (lab P d σ)).card = d+1 ∧
        ∃ x : X, ∀ E ∈ Finset.univ.image (lab P d σ), x ∈ closure E.val := by
      rw [hU]; exact U.2
    rw [dif_pos h, if_pos hU, Finsupp.single_apply]
    exact if_pos (Subtype.ext hU)
  · rw [if_neg hU]
    split
    · rw [Finsupp.single_apply]
      exact if_neg (fun e => hU (congrArg Subtype.val e))
    · rfl

theorem pullSign_strictMono {I J K : Type} [LinearOrder I] [LinearOrder J] [LinearOrder K]
    [DecidableEq J]
    (e : I → J) (he : StrictMono e) (g : J → K) (S : Finset I) :
    pullSign (g ∘ e) S = pullSign g (S.image e) := by
  unfold pullSign inversions
  congr 1
  refine Finset.card_bij (fun ab _ => (e ab.1, e ab.2)) ?_ ?_ ?_
  · intro ab h
    simp only [Finset.mem_filter, Finset.mem_product, Function.comp] at h ⊢
    exact ⟨⟨Finset.mem_image_of_mem _ h.1.1, Finset.mem_image_of_mem _ h.1.2⟩, he h.2.1, h.2.2⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he.injective h.1) (he.injective h.2)
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at h
    obtain ⟨⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩, hlt, hg⟩ := h
    refine ⟨(a', b'), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Function.comp]
    exact ⟨⟨ha', hb'⟩, he.lt_iff_lt.1 hlt, hg⟩

theorem coface_vertex (d : ℕ) (i : Fin (d+2)) (j : Fin (d+1)) :
    coface d i (Shadow.vertex d j) = Shadow.vertex (d+1) (i.succAbove j) := by
  refine Subtype.ext (funext fun k => ?_)
  change Fin (d+2) at k
  rw [coface_val]
  change (∑ l : Fin (d+1), if i.succAbove l = k then (if l = j then (1 : ℝ≥0) else 0) else 0) =
    if k = i.succAbove j then 1 else 0
  rw [Finset.sum_eq_single j]
  · simp [eq_comm]
  · intro l _ hl; simp [hl]
  · simp

theorem nu_bd_single (d : ℕ) (σ : C(Pt (d+1), X)) (x : X)
    (hx : ∀ t, x ∈ closure (Shadow.label P (σ t)).val) :
    nu P d (bd ℚ d (single ℚ σ 1)) =
      nerveBoundary ℚ P d (nu P (d+1) (single ℚ σ 1)) := by
  classical
  letI : DecidableEq (nerveFaces P d) := Classical.typeDecidableEq _
  have hfaces : ∀ i : Fin (d+2),
      lab P d (σ.comp (coface d i)) = lab P (d+1) σ ∘ i.succAbove := by
    intro i
    funext j
    show Shadow.label P (σ (coface d i (Shadow.vertex d j))) = _
    rw [coface_vertex]
    rfl
  have himg : ∀ i : Fin (d+2), Finset.univ.image (lab P (d+1) σ ∘ i.succAbove) =
      (Finset.univ.erase i).image (lab P (d+1) σ) := by
    intro i
    rw [← Finset.image_image, Fin.image_succAbove_univ, Finset.compl_singleton]
  have hsign : ∀ i : Fin (d+2), pullSign (lab P (d+1) σ ∘ i.succAbove) Finset.univ =
      pullSign (lab P (d+1) σ) (Finset.univ.erase i) := by
    intro i
    rw [pullSign_strictMono i.succAbove (Fin.strictMono_succAbove i), Fin.image_succAbove_univ,
      Finset.compl_singleton]
  apply Finsupp.ext
  intro U
  have hL : nu P d (bd ℚ d (single ℚ σ 1)) U =
      ((∑ a ∈ (Finset.univ : Finset (Fin (d+2))),
        if (Finset.univ.erase a).image (lab P (d+1) σ) = U.val then
          ImplicitAtlas.Full.SA.faceSign ℤ Finset.univ a *
            pullSign (lab P (d+1) σ) (Finset.univ.erase a) else 0 : ℤ) : ℚ) := by
    rw [bd_single, map_sum, Finsupp.finset_sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, nu_single, Finsupp.smul_apply, simplexImage_apply, hfaces, himg, hsign]
    have hf : ImplicitAtlas.Full.SA.faceSign ℤ (Finset.univ : Finset (Fin (d+2))) i =
        (-1) ^ (i : ℕ) := by
      unfold ImplicitAtlas.Full.SA.faceSign
      rw [show Finset.univ.filter (fun b => b < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
    rw [hf, smul_eq_mul]
    split <;> simp
  have hR : nerveBoundary ℚ P d (nu P (d+1) (single ℚ σ 1)) U =
      ((if (Finset.univ.image (lab P (d+1) σ)).card =
          (Finset.univ : Finset (Fin (d+2))).card then
        ∑ b ∈ Finset.univ.image (lab P (d+1) σ),
          if (Finset.univ.image (lab P (d+1) σ)).erase b = U.val then
            pullSign (lab P (d+1) σ) Finset.univ *
              ImplicitAtlas.Full.SA.faceSign ℤ (Finset.univ.image (lab P (d+1) σ)) b else 0
        else 0 : ℤ) : ℚ) := by
    rw [nu_single, simplexImage_eq, Finset.card_univ, Fintype.card_fin]
    by_cases hc : (Finset.univ.image (lab P (d+1) σ)).card = d+2
    · have h : (Finset.univ.image (lab P (d+1) σ)).card = d+1+1 ∧
          ∃ y : X, ∀ E ∈ Finset.univ.image (lab P (d+1) σ), y ∈ closure E.val := by
        refine ⟨hc, x, fun E hE => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hE
        exact hx _
      rw [dif_pos h, if_pos hc]
      unfold nerveBoundary
      rw [Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.finset_sum_apply,
        Int.cast_sum, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_coe_sort (Finset.univ.image (lab P (d+1) σ))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finsupp.single_apply]
      have hiff : nerveDelete (⟨_, h⟩ : nerveFaces P (d+1)) b = U ↔
          (Finset.univ.image (lab P (d+1) σ)).erase b.val = U.val := Subtype.ext_iff
      simp only [hiff]
      split <;> simp [ImplicitAtlas.Full.SA.faceSign]
    · rw [dif_neg (fun h => hc h.1), if_neg hc, map_zero, Finsupp.zero_apply, Int.cast_zero]
  have hpf := pullSign_face (lab P (d+1) σ) Finset.univ U.val
    (by rw [U.2.1, Finset.card_univ, Fintype.card_fin])
  rw [hL, hR]
  refine congrArg (fun z : ℤ => (z : ℚ)) ?_
  convert hpf

theorem nu_bd (d : ℕ) (z : singularChain ℚ X (d+1)) (hz : z ∈ Sm ℚ (Vset P) (d+1)) :
    nu P d (bd ℚ d z) = nerveBoundary ℚ P d (nu P (d+1) z) := by
  have h : Sm ℚ (Vset P) (d+1) ≤ LinearMap.eqLocus ((nu P d).comp (bd ℚ d))
      ((nerveBoundary ℚ P d).comp (nu P (d+1))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, ⟨x, hx⟩, rfl⟩
    exact nu_bd_single P d σ x (fun t => hx (Set.mem_range_self t))
  exact h hz

/-! ### The three assertions -/

theorem exists_small (d : ℕ) (y : VFC.HQ d X) :
    ∃ a : (singularChainComplex ℚ X).cycles d,
      (singularChainComplex ℚ X).homologyπ d a = y ∧ Shadow.Small P d a := by
  obtain ⟨a0, ha0⟩ := (ModuleCat.epi_iff_surjective
    ((singularChainComplex ℚ X).homologyπ d)).1 inferInstance y
  cases d with
  | zero => exact ⟨a0, ha0, small_zero P a0⟩
  | succ n =>
    have hc : bd ℚ n ((singularChainComplex ℚ X).iCycles (n+1) a0) = 0 :=
      ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (n+1) n) a0
    obtain ⟨s, hs, b, hsb⟩ := smallSimplices_boundary ℚ X X (Wset P) (isOpen_Wset P)
      (fun x => ⟨x, mem_Wset P x⟩) n ((singularChainComplex ℚ X).iCycles (n+1) a0)
      (show bd ℚ n ((singularChainComplex ℚ X).iCycles (n+1) a0) ∈ Sm ℚ (Wset P) n by
        rw [hc]; exact zero_mem _)
    refine ⟨a0 - (singularChainComplex ℚ X).toCycles (n+2) (n+1) b, ?_, ?_⟩
    · have h0 : (singularChainComplex ℚ X).homologyπ (n+1)
          ((singularChainComplex ℚ X).toCycles (n+2) (n+1) b) = 0 :=
        ConcreteCategory.congr_hom
          ((singularChainComplex ℚ X).toCycles_comp_homologyπ (n+2) (n+1)) b
      rw [map_sub, h0, sub_zero]
      exact ha0
    · have h1 : (singularChainComplex ℚ X).iCycles (n+1)
          ((singularChainComplex ℚ X).toCycles (n+2) (n+1) b) = bd ℚ (n+1) b :=
        ConcreteCategory.congr_hom ((singularChainComplex ℚ X).toCycles_i (n+2) (n+1)) b
      have h2 : (singularChainComplex ℚ X).iCycles (n+1)
          (a0 - (singularChainComplex ℚ X).toCycles (n+2) (n+1) b) = s := by
        rw [map_sub, h1]
        exact sub_eq_of_eq_add hsb
      rw [small_iff, h2]
      exact Sm_mono P _ hs

theorem Sop_pow_zero (N : ℕ) (z : singularChain ℚ X 0) : (Sop ℚ X 0 ^ N) z = z := by
  induction N with
  | zero => simp only [pow_zero, LinearMap.one_apply]
  | succ N ih => rw [pow_succ', LinearMap.mul_apply, ih, Sop_zero]

theorem compare (d : ℕ) (a a' : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small P d a) (ha' : Shadow.Small P d a')
    (h : (singularChainComplex ℚ X).homologyπ d a = (singularChainComplex ℚ X).homologyπ d a') :
    ∃ e : NerveGroup ℚ P (d+1),
      Shadow.nerveImage P d a - Shadow.nerveImage P d a' = nerveBoundary ℚ P d e := by
  have ex : (ShortComplex.mk ((singularChainComplex ℚ X).toCycles (d+1) d)
      ((singularChainComplex ℚ X).homologyπ d)
      ((singularChainComplex ℚ X).toCycles_comp_homologyπ (d+1) d)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((singularChainComplex ℚ X).homologyIsCokernel (d+1) d (ChainComplex.prev ℕ d))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex (a - a')
    (show (singularChainComplex ℚ X).homologyπ d (a - a') = 0 by rw [map_sub, h, sub_self])
  replace hb : (singularChainComplex ℚ X).toCycles (d+1) d b = a - a' := hb
  have hbd : bd ℚ d b =
      (singularChainComplex ℚ X).iCycles d a - (singularChainComplex ℚ X).iCycles d a' := by
    rw [← map_sub, ← hb]
    exact (ConcreteCategory.congr_hom ((singularChainComplex ℚ X).toCycles_i (d+1) d) b).symm
  obtain ⟨N, hN⟩ := exists_pow_small ℚ (Wset P) (isOpen_Wset P) (fun x => ⟨x, mem_Wset P x⟩)
    (d+1) b
  have hs : (Sop ℚ X (d+1) ^ N) b ∈ Sm ℚ (Vset P) (d+1) := Sm_mono P _ (hN N le_rfl)
  have hbs : bd ℚ d ((Sop ℚ X (d+1) ^ N) b) =
      (Sop ℚ X d ^ N) ((singularChainComplex ℚ X).iCycles d a -
        (singularChainComplex ℚ X).iCycles d a') := by
    rw [bd_Sop_pow, hbd]
  have key : ∃ w ∈ Sm ℚ (Vset P) (d+1), bd ℚ d w =
      (singularChainComplex ℚ X).iCycles d a - (singularChainComplex ℚ X).iCycles d a' := by
    have hac := (small_iff P d a).1 ha
    have hac' := (small_iff P d a').1 ha'
    cases d with
    | zero => exact ⟨_, hs, hbs.trans (Sop_pow_zero N _)⟩
    | succ n =>
      have tele : ∀ c : singularChain ℚ X (n+1), bd ℚ n c = 0 →
          (Sop ℚ X (n+1) ^ N) c = c + bd ℚ (n+1) (Tsum ℚ N (n+1) c) := by
        intro c hc
        have t := Tsum_telescope ℚ N n c
        have h0 : Tsum ℚ N n (0 : singularChain ℚ X n) = 0 := by simp [Tsum]
        rw [hc, h0, add_zero] at t
        rw [t]
        abel
      have hT : ∀ c ∈ Sm ℚ (Vset P) (n+1),
          Tsum ℚ N (n+1) c ∈ Sm ℚ (Vset P) (n+2) := fun c hc =>
        Submodule.sum_mem _ fun i _ => Top_mem_Sm ℚ (Vset P) (n+1) _
          (Sop_pow_mem_Sm ℚ (Vset P) (n+1) c hc i)
      have hz : ∀ c : (singularChainComplex ℚ X).cycles (n+1),
          bd ℚ n ((singularChainComplex ℚ X).iCycles (n+1) c) = 0 := fun c =>
        ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (n+1) n) c
      refine ⟨(Sop ℚ X (n+2) ^ N) b -
          Tsum ℚ N (n+1) ((singularChainComplex ℚ X).iCycles (n+1) a) +
          Tsum ℚ N (n+1) ((singularChainComplex ℚ X).iCycles (n+1) a'),
        add_mem (sub_mem hs (hT _ hac)) (hT _ hac'), ?_⟩
      rw [map_add, map_sub, hbs, map_sub, tele _ (hz a), tele _ (hz a')]
      abel
  obtain ⟨w, hw, hbw⟩ := key
  refine ⟨nu P (d+1) w, ?_⟩
  change nu P d ((singularChainComplex ℚ X).iCycles d a) -
    nu P d ((singularChainComplex ℚ X).iCycles d a') = _
  rw [← map_sub, ← hbw, nu_bd P d w hw]

theorem cycle (d : ℕ) (a : (singularChainComplex ℚ X).cycles (d+1))
    (ha : Shadow.Small P (d+1) a) :
    nerveBoundary ℚ P d (Shadow.nerveImage P (d+1) a) = 0 := by
  change nerveBoundary ℚ P d (nu P (d+1) ((singularChainComplex ℚ X).iCycles (d+1) a)) = 0
  rw [← nu_bd P d _ ((small_iff P (d+1) a).1 ha)]
  have h : bd ℚ d ((singularChainComplex ℚ X).iCycles (d+1) a) = 0 :=
    ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (d+1) d) a
  rw [h, map_zero]

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] (P : Pieces X) (d : ℕ),
      (∀ y : VFC.HQ d X, ∃ a : (singularChainComplex ℚ X).cycles d,
          (singularChainComplex ℚ X).homologyπ d a = y ∧ Shadow.Small P d a) ∧
      (∀ a a' : (singularChainComplex ℚ X).cycles d, Shadow.Small P d a → Shadow.Small P d a' →
          (singularChainComplex ℚ X).homologyπ d a = (singularChainComplex ℚ X).homologyπ d a' →
          ∃ e : NerveGroup ℚ P (d+1),
            Shadow.nerveImage P d a - Shadow.nerveImage P d a' = nerveBoundary ℚ P d e) ∧
      (∀ a : (singularChainComplex ℚ X).cycles (d+1), Shadow.Small P (d+1) a →
          nerveBoundary ℚ P d (Shadow.nerveImage P (d+1) a) = 0) :=
  fun _ _ P d => ⟨exists_small P d, compare P d, cycle P d⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains

end
