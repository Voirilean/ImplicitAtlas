import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Frame

/-!
# The orientation cone comparison `j_* o_{int} ≅ H⁰`
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.Impl.ReliefConvention
open ImplicitAtlas.Full.XP.ReliefStalks ImplicitAtlas.Full.XP.SheafImages

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

variable (R : Type) [CommRing R] (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]

theorem SA_univ (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) :
    Frame.SA (m := m) K = Set.univ := by
  rw [Frame.SA, Set.compl_univ_iff, Set.eq_empty_iff_forall_not_mem]
  intro y hy
  exact y.2 (hK hy)

theorem A_zero (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) (q : ℤ)
    (x : ((supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).obj K).X q) :
    x = 0 :=
  regrade_X_zero (singularPair R (Frame.SA (m := m) K)) (mm m) q
    (pair_univ_zero _ (SA_univ m M K hK)) x

/-! ### `H⁰` over compacta of the interior -/

def lamC (K : KSet M) (w : singularChain R M (m+1)) :
    ((regradeFunctor R (mm m)).obj (singularPair R (K.1ᶜ : Set M))).X (-1) :=
  rg (singularPair R (K.1ᶜ : Set M)) (mm m) (-1) (m+1) Frame.h1 (pr R (K.1ᶜ : Set M) (m+1) w)

theorem lamC_add (K : KSet M) (w w' : singularChain R M (m+1)) :
    lamC R m M K (w + w') = lamC R m M K w + lamC R m M K w' := by
  unfold lamC
  rw [map_add, map_add]

theorem lamC_smul (K : KSet M) (r : R) (w : singularChain R M (m+1)) :
    lamC R m M K (r • w) = r • lamC R m M K w := by
  unfold lamC
  rw [map_smul, map_smul]

theorem lam_coc (K : KSet M) (w : singularChain R M (m+1)) (hw : Rel R (K.1ᶜ : Set M) (m+1) w) :
    (shiftComplex (cone (Frame.uK (m := m) (M := M) R K)) (-1)).d 0 (0+1)
      (sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w)) = 0 := by
  refine (sh0_cocycle (Frame.uK (m := m) (M := M) R K) _ _).2 ⟨map_zero _, ?_⟩
  rw [map_zero, zero_add]
  exact rg_d_rel (K.1ᶜ : Set M) (mm m) (-1) (m+1) Frame.h1 0 (by norm_num) w hw

def lamW (K : KSet M) (w : singularChain R M (m+1)) (hw : Rel R (K.1ᶜ : Set M) (m+1) w) :
    (orientationConeK R (m+1) M).obj K :=
  cls (shiftComplex (cone (Frame.uK (m := m) (M := M) R K)) (-1)) 0
    (sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w)) (lam_coc R m M K w hw)

theorem lamW_add (K : KSet M) (w w' : singularChain R M (m+1))
    (hw : Rel R (K.1ᶜ : Set M) (m+1) w) (hw' : Rel R (K.1ᶜ : Set M) (m+1) w')
    (h : Rel R (K.1ᶜ : Set M) (m+1) (w + w')) :
    lamW R m M K (w + w') h = lamW R m M K w hw + lamW R m M K w' hw' := by
  have e : sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K (w + w')) =
      sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w) +
      sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w') := by
    rw [sh0_add, add_zero, lamC_add]
  have h2 : (shiftComplex (cone (Frame.uK (m := m) (M := M) R K)) (-1)).d 0 (0+1)
      (sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w) +
        sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w')) = 0 := by
    rw [← e]
    exact lam_coc R m M K _ h
  exact (cls_congr _ 0 (lam_coc R m M K _ h) h2 e).trans
    (cls_add _ 0 _ _ (lam_coc R m M K w hw) (lam_coc R m M K w' hw') h2)

theorem lamW_smul (K : KSet M) (r : R) (w : singularChain R M (m+1))
    (hw : Rel R (K.1ᶜ : Set M) (m+1) w) (h : Rel R (K.1ᶜ : Set M) (m+1) (r • w)) :
    lamW R m M K (r • w) h = r • lamW R m M K w hw := by
  have e : sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K (r • w)) =
      r • sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w) := by
    rw [sh0_smul, smul_zero, lamC_smul]
  have h2 : (shiftComplex (cone (Frame.uK (m := m) (M := M) R K)) (-1)).d 0 (0+1)
      (r • sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w)) = 0 := by
    rw [← e]
    exact lam_coc R m M K _ h
  exact (cls_congr _ 0 (lam_coc R m M K _ h) h2 e).trans
    (cls_smul _ 0 r _ (lam_coc R m M K w hw) h2)

theorem lamW_eq_zero (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M)
    (w : singularChain R M (m+1)) (hw : Rel R (K.1ᶜ : Set M) (m+1) w) :
    lamW R m M K w hw = 0 ↔ ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (K.1ᶜ : Set M) (m+1) w = 0 := by
  have h2' : mm m - ((m+1+1 : ℕ) : ℤ) = -2 := by
    unfold mm
    push_cast
    ring
  unfold lamW
  rw [cls_eq_zero _ (-1) 0 (by norm_num), cl_eq_zero_iff hw]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨α', β', rfl⟩ := sh1_surj (Frame.uK (m := m) (M := M) R K) x
    rw [sh_dm] at hx
    have h3 := (sh0_inj (Frame.uK (m := m) (M := M) R K) hx).2
    rw [A_zero R m M K hK _ α', map_zero, zero_add] at h3
    obtain ⟨y, rfl⟩ := rg_surj (singularPair R (K.1ᶜ : Set M)) (mm m) (-2) (m+1+1) h2' β'
    obtain ⟨q, rfl⟩ := pr_surj (R := R) (K.1ᶜ : Set M) (m+1+1) y
    have h4 : -(rg (singularPair R (K.1ᶜ : Set M)) (mm m) (-1) (m+1) Frame.h1
        (pr R (K.1ᶜ : Set M) (m+1) (bd R (m+1) q))) = lamC R m M K w := by
      rw [← d_pr, ← rg_d (singularPair R (K.1ᶜ : Set M)) (mm m) (-2) (m+1) (-1) h2' Frame.h1]
      exact h3
    refine ⟨-q, ?_⟩
    unfold lamC at h4
    rw [← map_neg, ← map_neg] at h4
    have h5 := rg_inj _ _ _ _ Frame.h1 h4
    rw [← pr_eq_zero, map_neg, sub_neg_eq_add, map_add, ← h5, map_neg, neg_add_cancel]
  · rintro ⟨q, hq⟩
    refine ⟨sh1 (Frame.uK (m := m) (M := M) R K) 0
      (-(rg (singularPair R (K.1ᶜ : Set M)) (mm m) (-2) (m+1+1) h2'
        (pr R (K.1ᶜ : Set M) (m+1+1) q))), ?_⟩
    rw [sh_dm]
    refine congrArg₂ (sh0 (Frame.uK (m := m) (M := M) R K)) (map_zero _) ?_
    rw [map_zero, zero_add, map_neg, neg_neg]
    refine (rg_d (singularPair R (K.1ᶜ : Set M)) (mm m) (-2) (m+1) (-1) h2' Frame.h1 _).trans ?_
    rw [d_pr]
    unfold lamC
    congr 1
    symm
    rw [← sub_eq_zero, ← map_sub, pr_eq_zero]
    exact hq

theorem lamW_congr (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M)
    (w w' : singularChain R M (m+1)) (hw : Rel R (K.1ᶜ : Set M) (m+1) w)
    (hw' : Rel R (K.1ᶜ : Set M) (m+1) w')
    (h : ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (K.1ᶜ : Set M) (m+1) w =
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (K.1ᶜ : Set M) (m+1) w') :
    lamW R m M K w hw = lamW R m M K w' hw' := by
  have hn : Rel R (K.1ᶜ : Set M) (m+1) ((-1 : R) • w') := rel_smul _ hw'
  have hs : Rel R (K.1ᶜ : Set M) (m+1) (w + (-1 : R) • w') := rel_add hw hn
  have h0 : lamW R m M K (w + (-1 : R) • w') hs = 0 := by
    rw [lamW_eq_zero R m M K hK, cl_add hw hn, cl_smul _ hw', h, neg_one_smul, add_neg_cancel]
  rw [lamW_add R m M K w _ hw hn, lamW_smul R m M K (-1) w' hw', neg_one_smul,
    add_neg_eq_zero] at h0
  exact h0

def lamF (K : KSet M) (v : (singularPair R (K.1ᶜ : Set M)).homology (m+1)) :
    (orientationConeK R (m+1) M).obj K :=
  lamW R m M K (Classical.choose (cl_surj (K.1ᶜ : Set M) (m+1) v))
    (Classical.choose_spec (cl_surj (K.1ᶜ : Set M) (m+1) v)).1

theorem lamF_cl (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) (w : singularChain R M (m+1))
    (hw : Rel R (K.1ᶜ : Set M) (m+1) w) :
    lamF R m M K (ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (K.1ᶜ : Set M) (m+1) w) =
      lamW R m M K w hw :=
  lamW_congr R m M K hK _ _ _ hw (Classical.choose_spec (cl_surj (K.1ᶜ : Set M) (m+1) _)).2

def lamL (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) :
    (singularPair R (K.1ᶜ : Set M)).homology (m+1) →ₗ[R] (orientationConeK R (m+1) M).obj K where
  toFun := lamF R m M K
  map_add' a b := by
    obtain ⟨w, hw, rfl⟩ := cl_surj (K.1ᶜ : Set M) (m+1) a
    obtain ⟨w', hw', rfl⟩ := cl_surj (K.1ᶜ : Set M) (m+1) b
    rw [← cl_add hw hw', lamF_cl R m M K hK _ (rel_add hw hw'), lamF_cl R m M K hK w hw,
      lamF_cl R m M K hK w' hw']
    exact lamW_add R m M K w w' hw hw' _
  map_smul' r a := by
    obtain ⟨w, hw, rfl⟩ := cl_surj (K.1ᶜ : Set M) (m+1) a
    show lamF R m M K (r • _) = r • lamF R m M K _
    rw [← cl_smul r hw, lamF_cl R m M K hK _ (rel_smul r hw), lamF_cl R m M K hK w hw]
    exact lamW_smul R m M K r w hw _

theorem lamL_cl (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) (w : singularChain R M (m+1))
    (hw : Rel R (K.1ᶜ : Set M) (m+1) w) :
    lamL R m M K hK (ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (K.1ᶜ : Set M) (m+1) w) =
      lamW R m M K w hw :=
  lamF_cl R m M K hK w hw

theorem lamL_bij (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) :
    Function.Bijective (lamL R m M K hK) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := cl_surj (K.1ᶜ : Set M) (m+1) v
    rw [lamL_cl R m M K hK w hw, lamW_eq_zero R m M K hK] at hv
    exact hv
  · intro z
    obtain ⟨c, hc, rfl⟩ := cls_surj (shiftComplex (cone (Frame.uK (m := m) (M := M) R K)) (-1)) 0 z
    obtain ⟨α, β, rfl⟩ := sh0_surj (Frame.uK (m := m) (M := M) R K) c
    have hc2 := ((sh0_cocycle (Frame.uK (m := m) (M := M) R K) α β).1 hc).2
    have hα : α = 0 := A_zero R m M K hK 0 α
    rw [hα, map_zero, zero_add] at hc2
    obtain ⟨y, rfl⟩ := rg_surj (singularPair R (K.1ᶜ : Set M)) (mm m) (-1) (m+1) Frame.h1 β
    obtain ⟨w, rfl⟩ := pr_surj (R := R) (K.1ᶜ : Set M) (m+1) y
    have hw : Rel R (K.1ᶜ : Set M) (m+1) w :=
      rel_of_rg_d (K.1ᶜ : Set M) (mm m) (-1) (m+1) Frame.h1 0 (by norm_num) w hc2
    refine ⟨ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (K.1ᶜ : Set M) (m+1) w, ?_⟩
    rw [lamL_cl R m M K hK w hw]
    refine cls_congr _ 0 _ _ ?_
    rw [hα]
    rfl

def lam (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) :
    (singularPair R (K.1ᶜ : Set M)).homology (m+1) ≃ₗ[R] (orientationConeK R (m+1) M).obj K :=
  LinearEquiv.ofBijective (lamL R m M K hK) (lamL_bij R m M K hK)

theorem lam_res (K L : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) (h : L.1 ⊆ K.1)
    (v : (singularPair R (K.1ᶜ : Set M)).homology (m+1)) :
    ((orientationConeK R (m+1) M).res K L h).hom (lam R m M K hK v) =
      lam R m M L (h.trans hK) (rs (K.1ᶜ : Set M) (L.1ᶜ) (compl_subset_compl.mpr h) (m+1) v) := by
  obtain ⟨w, hw, rfl⟩ := cl_surj (K.1ᶜ : Set M) (m+1) v
  have hwL : Rel R (L.1ᶜ : Set M) (m+1) w := rel_mono (R := R) (compl_subset_compl.mpr h) hw
  rw [rs_cl _ hw]
  change ((orientationConeK R (m+1) M).res K L h).hom (lamL R m M K hK _) =
    lamL R m M L (h.trans hK) _
  rw [lamL_cl R m M K hK w hw, lamL_cl R m M L (h.trans hK) w hwL]
  have hβ : ((supportPairK R (mm m) (ambientFamily M)).res K L h).f (-1) (lamC R m M K w) =
      lamC R m M L w := by
    refine (rg_map (singularPair R (K.1ᶜ : Set M)) (mm m) (-1) (m+1) Frame.h1
      (C' := singularPair R (L.1ᶜ : Set M))
      (pairMap R (K.1ᶜ : Set M) (L.1ᶜ) (ContinuousMap.id M) (fun _ hy hyL => hy (h hyL))) _).trans ?_
    rw [pairMap_pr, push_id]
    rfl
  have hφ : ((boundaryReliefComplex R (m+1) M).res K L h).f 0
      (sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w)) =
      sh0 (Frame.uK (m := m) (M := M) R L) 0 (lamC R m M L w) := by
    show sh0 (Frame.uK (m := m) (M := M) R L)
        (((supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).res K L h).f 0 0)
        (((supportPairK R (mm m) (ambientFamily M)).res K L h).f (-1) (lamC R m M K w)) = _
    rw [map_zero, hβ]
  have hcl : ((boundaryReliefComplex R (m+1) M).obj L).d 0 (0+1)
      (((boundaryReliefComplex R (m+1) M).res K L h).f 0
        (sh0 (Frame.uK (m := m) (M := M) R K) 0 (lamC R m M K w))) = 0 := by
    rw [hφ]
    exact lam_coc R m M L w hwL
  refine (cls_map ((boundaryReliefComplex R (m+1) M).res K L h) 0 _
    (lam_coc R m M K w hw) hcl).trans ?_
  exact cls_congr _ 0 _ _ hφ

/-! ### Excision to the interior -/

abbrev J (K : KSet ↥(interiorPoints (m+1) M)) : KSet M :=
  ⟨interiorInclusion (m+1) M '' K.1, K.2.image (interiorInclusion (m+1) M).continuous⟩

theorem J_int (K : KSet ↥(interiorPoints (m+1) M)) : (J m M K).1 ⊆ interiorPoints (m+1) M := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

theorem J_maps (K : KSet ↥(interiorPoints (m+1) M)) :
    Set.MapsTo (interiorInclusion (m+1) M) (K.1ᶜ) ((J m M K).1ᶜ) := by
  rintro y hy ⟨z, hz, e⟩
  exact hy (Subtype.val_injective e ▸ hz)

theorem J_bij (K : KSet ↥(interiorPoints (m+1) M)) :
    Function.Bijective (pm (R := R) (K.1ᶜ : Set ↥(interiorPoints (m+1) M)) ((J m M K).1ᶜ)
      (interiorInclusion (m+1) M) (J_maps m M K) (m+1)) := by
  refine emb_bij (R := R) (interiorInclusion (m+1) M)
    (interiorInclusion_isOpenEmbedding (m+1) M) (J m M K).1 (J m M K).2.isClosed ?_ _ ?_
    (J_maps m M K) (m+1)
  · rintro _ ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  · ext y
    refine not_congr ?_
    constructor
    · intro h
      exact ⟨y, h, rfl⟩
    · rintro ⟨z, hz, e⟩
      exact Subtype.val_injective e ▸ hz

def kap (K : KSet ↥(interiorPoints (m+1) M)) :
    (singularPair R (K.1ᶜ : Set ↥(interiorPoints (m+1) M))).homology (m+1) ≃ₗ[R]
      (orientationConeK R (m+1) M).obj (J m M K) :=
  (LinearEquiv.ofBijective _ (J_bij R m M K)).trans (lam R m M (J m M K) (J_int m M K))

theorem kap_res (K L : KSet ↥(interiorPoints (m+1) M)) (h : L.1 ⊆ K.1)
    (v : (singularPair R (K.1ᶜ : Set ↥(interiorPoints (m+1) M))).homology (m+1)) :
    ((orientationConeK R (m+1) M).res (J m M K) (J m M L) (image_mono h)).hom (kap R m M K v) =
      kap R m M L (rs (K.1ᶜ : Set ↥(interiorPoints (m+1) M)) (L.1ᶜ)
        (compl_subset_compl.mpr h) (m+1) v) := by
  refine (lam_res R m M (J m M K) (J m M L) (J_int m M K) (image_mono h) _).trans ?_
  refine congrArg (lam R m M (J m M L) (J_int m M L)) ?_
  show rs ((J m M K).1ᶜ) ((J m M L).1ᶜ) _ (m+1)
      (pm (R := R) _ _ (interiorInclusion (m+1) M) (J_maps m M K) (m+1) v) =
    pm (R := R) _ _ (interiorInclusion (m+1) M) (J_maps m M L) (m+1)
      (rs (K.1ᶜ) (L.1ᶜ) (compl_subset_compl.mpr h) (m+1) v)
  unfold rs
  rw [pm_comp, pm_comp]
  exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _

/-! ### The comparison map of sheaves -/

abbrev G := orientationConeK R (m+1) M

abbrev preU (U : Opens M) : Opens ↥(interiorPoints (m+1) M) :=
  ⟨interiorInclusion (m+1) M ⁻¹' U.1, U.2.preimage (interiorInclusion (m+1) M).continuous⟩

theorem J_sub (U : Opens M) (K : KSet ↥(interiorPoints (m+1) M)) (h : K.1 ⊆ (preU m M U).1) :
    (J m M K).1 ⊆ U.1 := by
  rintro _ ⟨y, hy, rfl⟩
  exact h hy

theorem theta_exists (U : Opens M) (s : insideSections (G R m M) U) :
    ∃ t : insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U),
      ∀ (K : KSet ↥(interiorPoints (m+1) M)) (h : K.1 ⊆ (preU m M U).1),
        (insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) K h).hom t =
          (kap R m M K).symm ((insideπ (G R m M) U (J m M K) (J_sub m M U K h)).hom s) := by
  refine inside_mk (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U)
    (fun K => (kap R m M K.1).symm
      ((insideπ (G R m M) U (J m M K.1) (J_sub m M U K.1 K.2)).hom s)) ?_
  intro K L h
  show rs (K.1.1ᶜ) (L.1.1ᶜ) (compl_subset_compl.mpr h) (m+1)
      ((kap R m M K.1).symm ((insideπ (G R m M) U (J m M K.1) _).hom s)) =
    (kap R m M L.1).symm ((insideπ (G R m M) U (J m M L.1) _).hom s)
  apply (kap R m M L.1).injective
  rw [← kap_res R m M K.1 L.1 h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact inside_proj_res (G R m M) U (J m M K.1) (J m M L.1) _ (image_mono h) s

def thetaF (U : Opens M) (s : insideSections (G R m M) U) :
    insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) :=
  Classical.choose (theta_exists R m M U s)

theorem thetaF_π (U : Opens M) (s : insideSections (G R m M) U)
    (K : KSet ↥(interiorPoints (m+1) M)) (h : K.1 ⊆ (preU m M U).1) :
    (insideπ (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) K h).hom
        (thetaF R m M U s) =
      (kap R m M K).symm ((insideπ (G R m M) U (J m M K) (J_sub m M U K h)).hom s) :=
  Classical.choose_spec (theta_exists R m M U s) K h

def thetaL (U : Opens M) : insideSections (G R m M) U →ₗ[R]
    insideSections (orientationK R (m+1) ↥(interiorPoints (m+1) M)) (preU m M U) where
  toFun := thetaF R m M U
  map_add' a b := by
    refine inside_elem_ext _ _ _ _ (fun K h => ?_)
    rw [map_add, thetaF_π, thetaF_π, thetaF_π, map_add, map_add]
  map_smul' r a := by
    refine inside_elem_ext _ _ _ _ (fun K h => ?_)
    rw [RingHom.id_apply, map_smul, thetaF_π, thetaF_π, map_smul, map_smul]

def theta : (alphaToOpen (G R m M)).diagram ⟶ (orientationM R (m+1) M).diagram where
  app U := ModuleCat.ofHom (thetaL R m M U.unop)
  naturality U V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    show thetaF R m M V.unop ((insideRes (G R m M) (leOfHom i.unop)).hom s) =
      (insideRes (orientationK R (m+1) ↥(interiorPoints (m+1) M))
        (show preU m M V.unop ≤ preU m M U.unop from
          fun _ hy => (leOfHom i.unop) hy)).hom (thetaF R m M U.unop s)
    refine inside_elem_ext _ _ _ _ (fun K h => ?_)
    rw [inside_res_apply, thetaF_π, thetaF_π, inside_res_apply]

/-! ### The sheaf `H⁰` -/

theorem G_sheaf : OpenSheafCondition (alphaToOpen (G R m M)) :=
  open_of_compact_sheaf _ (cone_sheaf R (m+1) M).1 (cone_sheaf R (m+1) M).2.1

theorem G_germ (K L : KSet M) (hL : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1) (b : (G R m M).obj L)
    (hb : ((G R m M).res L K h).hom b = 0) :
    ∃ N : KSet M, K.1 ⊆ interior N.1 ∧ ∃ g : N.1 ⊆ L.1, ((G R m M).res L N g).hom b = 0 := by
  obtain ⟨-, -, -, h3⟩ := (ImplicitAtlas.Full.XP.purity_proved (R := R) (X := M)).1
    (boundaryReliefComplex R (m+1) M) (relief_pureK R (m+1) M)
  obtain ⟨N, hN, g, hg⟩ := (h3 K).2 L hL h b hb
  exact ⟨N, hN, g, hg⟩

/-- The germ of a section at a boundary point vanishes when it vanishes on the interior. -/
theorem vanish_bdry (U : Opens M) (s : insideSections (G R m M) U)
    (hs : ∀ (K : KSet M) (hK : K.1 ⊆ U.1), K.1 ⊆ interiorPoints (m+1) M →
      (insideπ (G R m M) U K hK).hom s = 0)
    (x : M) (hx : x ∈ boundaryPoints (m+1) M) (hxU : x ∈ U) :
    ∃ V : Opens M, x ∈ V ∧ ∃ hVU : V ≤ U,
      (insideRes (G R m M) hVU).hom s = 0 := by
  obtain ⟨F, hF⟩ := frame_exists m M x hx U.1 U.2 hxU
  have hDU := F.D_sub_of U.1 hF
  have hxx : ({x} : Set M) ⊆ F.Vx := singleton_subset_iff.mpr F.x_mem_Vx
  obtain ⟨L, hL, hxL, hLV⟩ := exists_compact_between isCompact_singleton F.Vx.2 hxx
  let L' : KSet M := ⟨L, hL⟩
  have hLD : L'.1 ⊆ F.D.1 := hLV.trans F.Vx_sub_D
  have hLU : L'.1 ⊆ U.1 := hLD.trans hDU
  have hxL' : ({x} : Set M) ⊆ L'.1 := hxL.trans interior_subset
  obtain ⟨r, hr⟩ := (F.cl_gen R x F.x_mem).surjective
    ((insideπ (G R m M) U ⟨{x}, isCompact_singleton⟩ (singleton_subset_iff.mpr hxU)).hom s)
  have h0 : ((G R m M).res L' ⟨{x}, isCompact_singleton⟩ hxL').hom
      ((insideπ (G R m M) U L' hLU).hom s - r • F.cl R L' hLD) = 0 := by
    rw [map_sub, map_smul, F.cl_res R L' _ hLD hxL', inside_proj_res, sub_eq_zero]
    exact hr.symm
  obtain ⟨N, hxN, g, hg⟩ := G_germ R m M ⟨{x}, isCompact_singleton⟩ L' hxL hxL' _ h0
  have hND : N.1 ⊆ F.D.1 := g.trans hLD
  have hNU : N.1 ⊆ U.1 := hND.trans hDU
  have hsN : (insideπ (G R m M) U N hNU).hom s = r • F.cl R N hND := by
    rw [map_sub, map_smul, F.cl_res R L' _ hLD g, inside_proj_res, sub_eq_zero] at hg
    exact hg
  obtain ⟨z, hzN, hzV, hzi⟩ := F.int_near (interior N.1) isOpen_interior
    (hxN (mem_singleton x))
  have hzN' : ({z} : Set M) ⊆ N.1 := singleton_subset_iff.mpr (interior_subset hzN)
  have hr0 : r = 0 := by
    have hz0 : (insideπ (G R m M) U ⟨{z}, isCompact_singleton⟩ (hzN'.trans hNU)).hom s = 0 :=
      hs _ _ (singleton_subset_iff.mpr hzi)
    have e := inside_proj_res (G R m M) U N ⟨{z}, isCompact_singleton⟩ hNU hzN' s
    rw [hsN, map_smul, F.cl_res R N _ hND hzN', hz0] at e
    exact (F.cl_gen R z (hND (interior_subset hzN))).injective (a₁ := r) (a₂ := 0) (by
      show r • F.cl R _ _ = (0:R) • F.cl R _ _
      rw [zero_smul]
      exact e)
  refine ⟨⟨interior N.1, isOpen_interior⟩, hxN (mem_singleton x), fun y hy =>
    hNU (interior_subset hy), ?_⟩
  refine inside_elem_ext _ _ _ _ (fun K hK => ?_)
  rw [inside_res_apply, map_zero]
  have hKN : K.1 ⊆ N.1 := hK.trans interior_subset
  rw [← inside_proj_res (G R m M) U N K hNU hKN s, hsN, hr0, zero_smul, map_zero]

theorem vanish_of_int (U : Opens M) (s : insideSections (G R m M) U)
    (hs : ∀ (K : KSet M) (hK : K.1 ⊆ U.1), K.1 ⊆ interiorPoints (m+1) M →
      (insideπ (G R m M) U K hK).hom s = 0) : s = 0 := by
  let Uint : Opens M := U ⊓ ⟨interiorPoints (m+1) M, isOpen_interiorPoints (m+1) M⟩
  have hex : ∀ x : {x : M // x ∈ U ∧ x ∈ boundaryPoints (m+1) M},
      ∃ V : Opens M, x.1 ∈ V ∧ ∃ hVU : V ≤ U, (insideRes (G R m M) hVU).hom s = 0 :=
    fun x => vanish_bdry R m M U s hs x.1 x.2.2 x.2.1
  choose V hxV hVU hV using hex
  let C : Option {x : M // x ∈ U ∧ x ∈ boundaryPoints (m+1) M} → Opens M :=
    fun a => a.elim Uint V
  have hle : ∀ a, C a ≤ U := by
    intro a
    cases a with
    | none => exact inf_le_left
    | some x => exact hVU x
  refine sheaf_zero (alphaToOpen (G R m M)) (G_sheaf R m M) C U hle (fun y hy => ?_) s
    (fun a => ?_)
  · by_cases h : y ∈ boundaryPoints (m+1) M
    · exact Opens.mem_iSup.mpr ⟨some ⟨y, hy, h⟩, hxV ⟨y, hy, h⟩⟩
    · refine Opens.mem_iSup.mpr ⟨none, hy, ?_⟩
      by_contra h'
      exact h h'
  · cases a with
    | none =>
      show (insideRes (G R m M) (inf_le_left : Uint ≤ U)).hom s = 0
      refine inside_elem_ext _ _ _ _ (fun K hK => ?_)
      rw [inside_res_apply, map_zero]
      exact hs _ _ (fun y hy => (hK hy).2)
    | some x => exact hV x

/-- A compactum of the interior is the image of a compactum. -/
theorem J_surj (K : KSet M) (hK : K.1 ⊆ interiorPoints (m+1) M) :
    ∃ K' : KSet ↥(interiorPoints (m+1) M), J m M K' = K := by
  have himg : interiorInclusion (m+1) M '' (interiorInclusion (m+1) M ⁻¹' K.1) = K.1 := by
    rw [image_preimage_eq_inter_range]
    exact inter_eq_left.mpr (fun y hy => ⟨⟨y, hK hy⟩, rfl⟩)
  have hc : IsCompact (interiorInclusion (m+1) M ⁻¹' K.1) := by
    rw [(interiorInclusion_isOpenEmbedding (m+1) M).isEmbedding.isCompact_iff, himg]
    exact K.2
  exact ⟨⟨_, hc⟩, Subtype.ext himg⟩

theorem theta_injective (U : Opens M) : Function.Injective (thetaL R m M U) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine vanish_of_int R m M U s (fun K hK hKi => ?_)
  obtain ⟨K', rfl⟩ := J_surj m M K hKi
  have h : K'.1 ⊆ (preU m M U).1 := fun y hy => hK ⟨y, hy, rfl⟩
  have e := thetaF_π R m M U s K' h
  change thetaF R m M U s = 0 at hs
  rw [hs, map_zero] at e
  exact (LinearEquiv.map_eq_zero_iff _).1 e.symm

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
