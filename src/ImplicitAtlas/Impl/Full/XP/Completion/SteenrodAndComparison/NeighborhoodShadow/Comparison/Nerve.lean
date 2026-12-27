import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Ordered

/-!
Ordered and oriented chains of the closed-cover nerve, and contiguous maps of nerves
(Pardon, arXiv:1309.2370, A.9.9).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

open ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

variable {X : Type} [TopologicalSpace X] (P : Pieces X)

local instance (priority := high) cmpOrder (Q : Pieces X) : LinearOrder ↥Q.parts := nerveOrder Q

local instance (priority := high) cmpDecEq (Q : Pieces X) : DecidableEq ↥Q.parts :=
  (nerveOrder Q).decidableEq

local instance (priority := high) cmpPreorder (Q : Pieces X) : Preorder ↥Q.parts :=
  (nerveOrder Q).toPreorder

/-- A set of pieces whose closures have a common point. -/
def Phi (S : Set ↥P.parts) : Prop := ∃ x : X, ∀ E ∈ S, x ∈ closure E.val

theorem Phi_mono (s t : Set ↥P.parts) (h : s ⊆ t) (ht : Phi P t) : Phi P s :=
  ⟨ht.choose, fun E hE => ht.choose_spec E (h hE)⟩

/-- The oriented simplex of an ordered vertex sequence. -/
def alt1 (d : ℕ) (g : Fin (d+1) → ↥P.parts) : NerveGroup ℚ P d := by
  classical
  exact if h : (Finset.univ.image g).card = d+1 ∧
      ∃ x : X, ∀ E ∈ Finset.univ.image g, x ∈ closure E.val then
    Finsupp.single (⟨_, h⟩ : nerveFaces P d) (pullSign g Finset.univ : ℚ)
  else 0

def alt (d : ℕ) : Ord ↥P.parts d →ₗ[ℚ] NerveGroup ℚ P d := Finsupp.linearCombination ℚ (alt1 P d)

theorem alt_single (d : ℕ) (g : Fin (d+1) → ↥P.parts) :
    alt P d (Finsupp.single g 1) = alt1 P d g :=
  (Finsupp.linearCombination_single (v := alt1 P d) ℚ 1 g).trans (one_smul _ _)

theorem simplexImage_alt1 (d : ℕ) (σ : C(ImplicitAtlas.Full.HA.SmallChains.Pt d, X)) :
    Shadow.simplexImage P d σ = alt1 P d (lab P d σ) := by
  rw [simplexImage_eq]
  unfold alt1
  congr

theorem alt1_apply (d : ℕ) (g : Fin (d+1) → ↥P.parts) (U : nerveFaces P d) :
    alt1 P d g U = if Finset.univ.image g = U.val then (pullSign g Finset.univ : ℚ) else 0 := by
  classical
  letI : DecidableEq (nerveFaces P d) := Classical.typeDecidableEq _
  unfold alt1
  by_cases hU : Finset.univ.image g = U.val
  · have h : (Finset.univ.image g).card = d+1 ∧
        ∃ x : X, ∀ E ∈ Finset.univ.image g, x ∈ closure E.val := by
      rw [hU]; exact U.2
    rw [dif_pos h, if_pos hU, Finsupp.single_apply]
    exact if_pos (Subtype.ext hU)
  · rw [if_neg hU]
    split
    · rw [Finsupp.single_apply]
      exact if_neg (fun e => hU (congrArg Subtype.val e))
    · rfl

theorem alt_bd_single (d : ℕ) (g : Fin (d+2) → ↥P.parts) (x : X) (hx : ∀ i, x ∈ closure (g i).val) :
    alt P d (ob d (Finsupp.single g 1)) =
      nerveBoundary ℚ P d (alt P (d+1) (Finsupp.single g 1)) := by
  classical
  letI : DecidableEq (nerveFaces P d) := Classical.typeDecidableEq _
  have himg : ∀ i : Fin (d+2), Finset.univ.image (g ∘ i.succAbove) =
      (Finset.univ.erase i).image g := by
    intro i
    rw [← Finset.image_image, Fin.image_succAbove_univ, Finset.compl_singleton]
  have hsign : ∀ i : Fin (d+2), pullSign (g ∘ i.succAbove) Finset.univ =
      pullSign g (Finset.univ.erase i) := by
    intro i
    rw [pullSign_strictMono i.succAbove (Fin.strictMono_succAbove i), Fin.image_succAbove_univ,
      Finset.compl_singleton]
  apply Finsupp.ext
  intro U
  have hL : alt P d (ob d (Finsupp.single g 1)) U =
      ((∑ a ∈ (Finset.univ : Finset (Fin (d+2))),
        if (Finset.univ.erase a).image g = U.val then
          ImplicitAtlas.Full.SA.faceSign ℤ Finset.univ a *
            pullSign g (Finset.univ.erase a) else 0 : ℤ) : ℚ) := by
    rw [ob_single, map_sum, Finsupp.finset_sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, alt_single, Finsupp.smul_apply, alt1_apply, himg, hsign]
    have hf : ImplicitAtlas.Full.SA.faceSign ℤ (Finset.univ : Finset (Fin (d+2))) i =
        (-1) ^ (i : ℕ) := by
      unfold ImplicitAtlas.Full.SA.faceSign
      rw [show Finset.univ.filter (fun b => b < i) = Finset.Iio i by ext; simp, Fin.card_Iio]
    rw [hf, smul_eq_mul]
    split <;> simp
  have hR : nerveBoundary ℚ P d (alt P (d+1) (Finsupp.single g 1)) U =
      ((if (Finset.univ.image g).card = (Finset.univ : Finset (Fin (d+2))).card then
        ∑ b ∈ Finset.univ.image g,
          if (Finset.univ.image g).erase b = U.val then
            pullSign g Finset.univ *
              ImplicitAtlas.Full.SA.faceSign ℤ (Finset.univ.image g) b else 0
        else 0 : ℤ) : ℚ) := by
    rw [alt_single]
    unfold alt1
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases hc : (Finset.univ.image g).card = d+2
    · have h : (Finset.univ.image g).card = d+1+1 ∧
          ∃ y : X, ∀ E ∈ Finset.univ.image g, y ∈ closure E.val := by
        refine ⟨hc, x, fun E hE => ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hE
        exact hx _
      rw [dif_pos h, if_pos hc]
      unfold nerveBoundary
      rw [Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.finset_sum_apply,
        Int.cast_sum, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_coe_sort (Finset.univ.image g)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finsupp.single_apply]
      have hiff : nerveDelete (⟨_, h⟩ : nerveFaces P (d+1)) b = U ↔
          (Finset.univ.image g).erase b.val = U.val := Subtype.ext_iff
      simp only [hiff]
      split <;> simp [ImplicitAtlas.Full.SA.faceSign]
    · rw [dif_neg (fun h => hc h.1), if_neg hc, map_zero, Finsupp.zero_apply, Int.cast_zero]
  have hpf := pullSign_face g Finset.univ U.val
    (by rw [U.2.1, Finset.card_univ, Fintype.card_fin])
  rw [hL, hR]
  refine congrArg (fun z : ℤ => (z : ℚ)) ?_
  convert hpf

theorem alt_bd (d : ℕ) {z : Ord ↥P.parts (d+1)} (hz : z ∈ InF (Phi P) (d+1)) :
    alt P d (ob d z) = nerveBoundary ℚ P d (alt P (d+1) z) := by
  refine eq_on_InF (f := (alt P d).comp (ob d))
    (g := (nerveBoundary ℚ P d).comp (alt P (d+1))) (fun g hg => ?_) hz
  obtain ⟨x, hx⟩ := hg
  exact alt_bd_single P d g x (fun i => hx _ (Set.mem_range_self i))

/-! ### The sorted section -/

def beta1 (d : ℕ) (T : nerveFaces P d) : Fin (d+1) → ↥P.parts :=
  fun i => T.1.orderEmbOfFin T.2.1 i

def beta (d : ℕ) : NerveGroup ℚ P d →ₗ[ℚ] Ord ↥P.parts d :=
  Finsupp.linearCombination ℚ (fun T : nerveFaces P d => Finsupp.single (beta1 P d T) 1)

theorem beta_single (d : ℕ) (T : nerveFaces P d) (r : ℚ) :
    beta P d (Finsupp.single T r) = r • Finsupp.single (beta1 P d T) 1 :=
  Finsupp.linearCombination_single ℚ r T

theorem beta1_strictMono (d : ℕ) (T : nerveFaces P d) : StrictMono (beta1 P d T) :=
  (T.1.orderEmbOfFin T.2.1).strictMono

theorem beta1_image (d : ℕ) (T : nerveFaces P d) : Finset.univ.image (beta1 P d T) = T.1 := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Finset.range_orderEmbOfFin T.1 T.2.1

theorem beta1_mem (d : ℕ) (T : nerveFaces P d) (i : Fin (d+1)) : beta1 P d T i ∈ T.1 :=
  Finset.orderEmbOfFin_mem T.1 T.2.1 i

theorem beta1_Phi (d : ℕ) (T : nerveFaces P d) : Phi P (Set.range (beta1 P d T)) := by
  obtain ⟨x, hx⟩ := T.2.2
  refine ⟨x, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hx _ (beta1_mem P d T i)

theorem pullSign_eq_one (d : ℕ) (g : Fin (d+1) → ↥P.parts) (hg : StrictMono g) :
    pullSign g Finset.univ = 1 := by
  have h : inversions g Finset.univ = 0 := by
    unfold inversions
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨hab, hba⟩
    exact lt_asymm (hg hab) hba
  rw [pullSign, h, pow_zero]

theorem alt1_beta1 (d : ℕ) (T : nerveFaces P d) : alt1 P d (beta1 P d T) = Finsupp.single T 1 := by
  classical
  letI : DecidableEq (nerveFaces P d) := Classical.typeDecidableEq _
  refine Finsupp.ext fun U => ?_
  rw [alt1_apply, beta1_image, Finsupp.single_apply, pullSign_eq_one P d _ (beta1_strictMono P d T),
    Int.cast_one]
  exact if_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ rfl rfl

theorem alt_beta (d : ℕ) (c : NerveGroup ℚ P d) : alt P d (beta P d c) = c := by
  have h : (alt P d).comp (beta P d) = LinearMap.id := by
    refine Finsupp.lhom_ext fun T r => ?_
    rw [LinearMap.comp_apply, beta_single, map_smul, alt_single, alt1_beta1, LinearMap.id_apply,
      Finsupp.smul_single_one]
  exact LinearMap.congr_fun h c

theorem beta_mem (d : ℕ) (c : NerveGroup ℚ P d) : beta P d c ∈ InF (Phi P) d := by
  rw [beta, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (single_mem_InF (beta1_Phi P d T) _)

/-- Sorted simplices whose closures meet. -/
def Sorted (d : ℕ) : Submodule ℚ (Ord ↥P.parts d) :=
  Finsupp.supported ℚ ℚ {g : Fin (d+1) → ↥P.parts | StrictMono g ∧ Phi P (Set.range g)}

theorem beta_alt_strict (d : ℕ) (g : Fin (d+1) → ↥P.parts) (hg : StrictMono g)
    (hΦ : Phi P (Set.range g)) : beta P d (alt1 P d g) = Finsupp.single g 1 := by
  have h : (Finset.univ.image g).card = d+1 ∧
      ∃ x : X, ∀ E ∈ Finset.univ.image g, x ∈ closure E.val := by
    refine ⟨by rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ,
      Fintype.card_fin], hΦ.choose, fun E hE => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hE
    exact hΦ.choose_spec _ (Set.mem_range_self i)
  have e : beta1 P d ⟨_, h⟩ = g := by
    refine (Finset.orderEmbOfFin_unique h.1 (fun i => ?_) hg).symm
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have e2 : alt1 P d g = Finsupp.single (⟨_, h⟩ : nerveFaces P d) 1 := by
    have := alt1_beta1 P d ⟨_, h⟩
    rwa [e] at this
  rw [e2, beta_single, one_smul, e]

theorem beta_alt_sorted (d : ℕ) {z : Ord ↥P.parts d} (hz : z ∈ Sorted P d) :
    beta P d (alt P d z) = z := by
  have h : Sorted P d ≤ LinearMap.eqLocus ((beta P d).comp (alt P d)) LinearMap.id := by
    rw [Sorted, Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    change beta P d (alt P d (Finsupp.single g 1)) = Finsupp.single g 1
    rw [alt_single, beta_alt_strict P d g hg.1 hg.2]
  exact h hz

theorem ob_beta_sorted (d : ℕ) (c : NerveGroup ℚ P (d+1)) :
    ob d (beta P (d+1) c) ∈ Sorted P d := by
  rw [beta, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun T _ => ?_
  rw [map_smul, ob_single]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  refine Finsupp.single_mem_supported ℚ 1 ⟨?_, ?_⟩
  · exact (beta1_strictMono P (d+1) T).comp (Fin.strictMono_succAbove i)
  · exact Phi_mono P _ _ (Set.range_comp_subset_range _ _) (beta1_Phi P (d+1) T)

theorem ob_beta (d : ℕ) (c : NerveGroup ℚ P (d+1)) :
    ob d (beta P (d+1) c) = beta P d (nerveBoundary ℚ P d c) := by
  rw [← beta_alt_sorted P d (ob_beta_sorted P d c), alt_bd P d (beta_mem P (d+1) c), alt_beta]

/-! ### Maps of nerves -/

theorem nerveMap_alt {Q : Pieces X} (a : NerveArrow P Q) (d : ℕ) (c : NerveGroup ℚ P d) :
    nerveMap ℚ a d c = alt Q d (omap a.vertex d (beta P d c)) := by
  classical
  have h : nerveMap ℚ a d = (alt Q d).comp ((omap a.vertex d).comp (beta P d)) := by
    refine Finsupp.lhom_ext fun T r => ?_
    letI : DecidableEq (nerveFaces Q d) := Classical.typeDecidableEq _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, beta_single, map_smul, map_smul, omap_single,
      alt_single]
    unfold nerveMap
    rw [Finsupp.linearCombination_single]
    congr 1
    refine Finsupp.ext fun U => ?_
    have himg : Finset.univ.image (a.vertex ∘ beta1 P d T) = T.1.image a.vertex := by
      rw [← Finset.image_image, beta1_image]
    rw [alt1_apply, himg]
    split
    · rename_i hinj
      rw [Finsupp.single_apply]
      have hs : pullSign (a.vertex ∘ beta1 P d T) Finset.univ = pullSign a.vertex T.1 := by
        rw [pullSign_strictMono (beta1 P d T) (beta1_strictMono P d T), beta1_image]
      rw [hs]
      refine if_congr ?_ rfl rfl
      have himgS : (a.imageFace T hinj).val = T.1.image a.vertex := by
        change a.imageSet T = T.1.image a.vertex
        unfold NerveArrow.imageSet
        congr
      rw [Subtype.ext_iff, himgS]
    · rename_i hinj
      rw [Finsupp.zero_apply, if_neg]
      intro e
      refine hinj (Finset.card_image_iff.1 ?_)
      rw [e, U.2.1, T.2.1]
  exact LinearMap.congr_fun h c

/-- Cycles of the nerve. -/
def cyc : (d : ℕ) → Submodule ℚ (NerveGroup ℚ P d)
  | 0 => ⊤
  | k+1 => LinearMap.ker (nerveBoundary ℚ P k)

theorem ob_beta_cyc (k : ℕ) {c : NerveGroup ℚ P (k+1)} (hc : c ∈ cyc P (k+1)) :
    ob k (beta P (k+1) c) = 0 := by
  change c ∈ LinearMap.ker (nerveBoundary ℚ P k) at hc
  rw [ob_beta, LinearMap.mem_ker.1 hc, map_zero]

/-- Contiguous maps of nerves agree on cycles up to boundaries. -/
theorem contiguous {Q : Pieces X} (a b : NerveArrow P Q)
    (hab : ∀ S : Set ↥P.parts, Phi P S → Phi Q (a.vertex '' S ∪ b.vertex '' S)) (d : ℕ)
    (c : NerveGroup ℚ P d) (hc : c ∈ cyc P d) :
    nerveMap ℚ b d c - nerveMap ℚ a d c ∈ LinearMap.range (nerveBoundary ℚ Q d) := by
  have H := carrier_homotopy (W := ↥P.parts) (W' := ↥Q.parts)
    (K := fun S => a.vertex '' S ∪ b.vertex '' S)
    (φ := fun d => omap a.vertex d) (ψ := fun d => omap b.vertex d) (Φ := Phi P)
    (Phi_mono P)
    (fun s t h => Set.union_subset_union (Set.image_subset _ h) (Set.image_subset _ h))
    (fun s _ hs => (hs.image _).inl)
    (fun d w _ => by
      rw [omap_single]
      refine single_mem_InF ?_ _
      rw [Set.range_comp]
      exact Set.subset_union_left)
    (fun d w _ => by
      rw [omap_single]
      refine single_mem_InF ?_ _
      rw [Set.range_comp]
      exact Set.subset_union_right)
    (fun d z _ => ob_omap _ d z) (fun d z _ => ob_omap _ d z)
    (fun w _ => by rw [omap_single, omap_single, eps_single, eps_single])
  set z := beta P d c with hz
  have hzm : z ∈ InF (Phi P) d := beta_mem P d c
  have hu := H.2.2 (Phi Q) (Phi_mono Q) hab d z hzm
  set u := hom (fun S => a.vertex '' S ∪ b.vertex '' S) (fun d => omap a.vertex d)
    (fun d => omap b.vertex d) d z with hudef
  have hob : ob d u = omap b.vertex d z - omap a.vertex d z := by
    cases d with
    | zero => exact H.1 z hzm
    | succ k =>
      have h := H.2.1 k z hzm
      rw [hz, ob_beta_cyc P k hc, map_zero, sub_zero, ← hz] at h
      exact h
  refine ⟨alt Q (d+1) u, ?_⟩
  rw [← alt_bd Q d hu, hob, map_sub, nerveMap_alt P b d c, nerveMap_alt P a d c]

/-- A cycle of ordered simplices is homologous to its sorted oriented form. -/
theorem sorted_homotopy (d : ℕ) (z : Ord ↥P.parts d) (hz : z ∈ InF (Phi P) d)
    (hcyc : match d, z with
      | 0, _ => True
      | k+1, z => ob k z = 0) :
    ∃ u ∈ InF (Phi P) (d+1), ob d u = z - beta P d (alt P d z) := by
  have H := carrier_homotopy (W := ↥P.parts) (W' := ↥P.parts) (K := fun S => S)
    (φ := fun d => (beta P d).comp (alt P d)) (ψ := fun _ => LinearMap.id) (Φ := Phi P)
    (Phi_mono P) (fun _ _ h => h) (fun _ _ hs => hs)
    (fun d w _ => by
      classical
      rw [LinearMap.comp_apply, alt_single]
      unfold alt1
      split
      · rename_i h
        rw [beta_single]
        refine Submodule.smul_mem _ _ (single_mem_InF ?_ _)
        rintro _ ⟨i, rfl⟩
        have hm := beta1_mem P d ⟨_, h⟩ i
        obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hm
        exact ⟨j, hj⟩
      · rw [map_zero]
        exact zero_mem _)
    (fun d w _ => by
      rw [LinearMap.id_apply]
      exact single_mem_InF (Φ := fun s => s ⊆ Set.range w) (fun _ h => h) _)
    (fun d z hz => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ob_beta, ← alt_bd P d hz])
    (fun _ _ _ => rfl)
    (fun w hw => by
      have hmono : StrictMono w := fun a b h => absurd h (by
        rw [Subsingleton.elim a b]; exact lt_irrefl _)
      rw [LinearMap.comp_apply, LinearMap.id_apply, alt_single, beta_alt_strict P 0 w hmono hw])
  have hu := H.2.2 (Phi P) (Phi_mono P) (fun _ h => h) d z hz
  refine ⟨_, hu, ?_⟩
  cases d with
  | zero => exact H.1 z hz
  | succ k =>
    have h := H.2.1 k z hz
    rw [hcyc, map_zero, sub_zero] at h
    exact h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
