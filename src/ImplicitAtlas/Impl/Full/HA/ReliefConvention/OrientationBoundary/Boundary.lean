import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationBoundary.Glue

/-!
# The target of the boundary map, and the boundary sequence
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.Impl.ReliefConvention
open ImplicitAtlas.Full.XP.ReliefStalks ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

variable (R : Type) [CommRing R] (m : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]

abbrev SB (K : KSet M) : ComplexOf R :=
  (supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).obj K

abbrev TB (K : KSet M) : ComplexOf R := (boundaryTargetComplex R (m+1) M).obj K

def tx (K : KSet M) (x : (SB R m M K).X 0) : (TB R m M K).X 0 := x

def tx1 (K : KSet M) (x : (SB R m M K).X (-1)) : (TB R m M K).X (-1) := x

def tx2 (K : KSet M) (x : (SB R m M K).X 1) : (TB R m M K).X 1 := x

theorem t_d0 (K : KSet M) (x : (SB R m M K).X 0) :
    (TB R m M K).d 0 1 (tx R m M K x) = tx2 R m M K ((SB R m M K).d 0 1 x) := by
  show shiftSign R (-1) • (shiftSign R 1 • (SB R m M K).d 0 1 x) = (SB R m M K).d 0 1 x
  rw [shiftSign_neg_one, shiftSign_one, neg_one_smul, neg_one_smul, neg_neg]

theorem t_dm (K : KSet M) (x : (SB R m M K).X (-1)) :
    (TB R m M K).d (-1) 0 (tx1 R m M K x) = tx R m M K ((SB R m M K).d (-1) 0 x) := by
  show shiftSign R (-1) • (shiftSign R 1 • (SB R m M K).d (-1) 0 x) = (SB R m M K).d (-1) 0 x
  rw [shiftSign_neg_one, shiftSign_one, neg_one_smul, neg_one_smul, neg_neg]

def tC (K : KSet M) (w : singularChain R ↥(boundaryPoints (m+1) M) m) : (SB R m M K).X 0 :=
  rg (singularPair R (Frame.SA (m := m) K)) (mm m) 0 m Frame.h0 (pr R (Frame.SA (m := m) K) m w)

theorem t_cyc (K : KSet M) (w : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) :
    (TB R m M K).d 0 (0+1) (tx R m M K (tC R m M K w)) = 0 := by
  change (TB R m M K).d 0 1 (tx R m M K (tC R m M K w)) = 0
  rw [t_d0]
  have h : (SB R m M K).d 0 1 (tC R m M K w) = 0 :=
    rg_d_rel (Frame.SA (m := m) K) (mm m) 0 m Frame.h0 1 (by norm_num) w hw
  rw [h]
  rfl

def tW (K : KSet M) (w : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) : (boundaryTargetK R (m+1) M).obj K :=
  cls (TB R m M K) 0 (tx R m M K (tC R m M K w)) (t_cyc R m M K w hw)

theorem tW_add (K : KSet M) (w w' : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) (hw' : Rel R (Frame.SA (m := m) K) m w')
    (h : Rel R (Frame.SA (m := m) K) m (w + w')) :
    tW R m M K (w + w') h = tW R m M K w hw + tW R m M K w' hw' := by
  have e : tx R m M K (tC R m M K (w + w')) =
      tx R m M K (tC R m M K w) + tx R m M K (tC R m M K w') := by
    show tC R m M K (w + w') = tC R m M K w + tC R m M K w'
    unfold tC
    rw [map_add, map_add]
  have h2 : (TB R m M K).d 0 (0+1)
      (tx R m M K (tC R m M K w) + tx R m M K (tC R m M K w')) = 0 := by
    rw [← e]
    exact t_cyc R m M K _ h
  exact (cls_congr _ 0 (t_cyc R m M K _ h) h2 e).trans
    (cls_add _ 0 _ _ (t_cyc R m M K w hw) (t_cyc R m M K w' hw') h2)

theorem tW_smul (K : KSet M) (r : R) (w : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) (h : Rel R (Frame.SA (m := m) K) m (r • w)) :
    tW R m M K (r • w) h = r • tW R m M K w hw := by
  have e : tx R m M K (tC R m M K (r • w)) = r • tx R m M K (tC R m M K w) := by
    show tC R m M K (r • w) = r • tC R m M K w
    unfold tC
    rw [map_smul, map_smul]
  have h2 : (TB R m M K).d 0 (0+1) (r • tx R m M K (tC R m M K w)) = 0 := by
    rw [← e]
    exact t_cyc R m M K _ h
  exact (cls_congr _ 0 (t_cyc R m M K _ h) h2 e).trans
    (cls_smul _ 0 r _ (t_cyc R m M K w hw) h2)

theorem tW_eq_zero (K : KSet M) (w : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) :
    tW R m M K w hw = 0 ↔
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (Frame.SA (m := m) K) m w = 0 := by
  unfold tW
  rw [cls_eq_zero _ (-1) 0 (by norm_num), cl_eq_zero_iff hw]
  constructor
  · rintro ⟨x, hx⟩
    change (TB R m M K).d (-1) 0 (tx1 R m M K x) = tx R m M K (tC R m M K w) at hx
    rw [t_dm] at hx
    have h3 : (SB R m M K).d (-1) 0 x = tC R m M K w := hx
    obtain ⟨y, rfl⟩ := rg_surj (singularPair R (Frame.SA (m := m) K)) (mm m) (-1) (m+1) Frame.h1 x
    obtain ⟨q, rfl⟩ := pr_surj (R := R) (Frame.SA (m := m) K) (m+1) y
    have h4 : rg (singularPair R (Frame.SA (m := m) K)) (mm m) 0 m Frame.h0
        (pr R (Frame.SA (m := m) K) m (bd R m q)) = tC R m M K w := by
      rw [← d_pr, ← rg_d (singularPair R (Frame.SA (m := m) K)) (mm m) (-1) m 0 Frame.h1 Frame.h0]
      exact h3
    refine ⟨q, ?_⟩
    have h5 := rg_inj _ _ _ _ Frame.h0 h4
    rw [← pr_eq_zero, map_sub, h5, sub_self]
  · rintro ⟨q, hq⟩
    refine ⟨rg (singularPair R (Frame.SA (m := m) K)) (mm m) (-1) (m+1) Frame.h1
      (pr R (Frame.SA (m := m) K) (m+1) q), ?_⟩
    change (TB R m M K).d (-1) 0 (tx1 R m M K _) = tx R m M K (tC R m M K w)
    rw [t_dm]
    show (SB R m M K).d (-1) 0 _ = tC R m M K w
    refine (rg_d (singularPair R (Frame.SA (m := m) K)) (mm m) (-1) m 0 Frame.h1 Frame.h0 _).trans ?_
    rw [d_pr]
    unfold tC
    congr 1
    symm
    rw [← sub_eq_zero, ← map_sub, pr_eq_zero]
    exact hq

theorem tW_congr (K : KSet M) (w w' : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) (hw' : Rel R (Frame.SA (m := m) K) m w')
    (h : ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (Frame.SA (m := m) K) m w =
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (Frame.SA (m := m) K) m w') :
    tW R m M K w hw = tW R m M K w' hw' := by
  have hn : Rel R (Frame.SA (m := m) K) m ((-1 : R) • w') := rel_smul _ hw'
  have hs : Rel R (Frame.SA (m := m) K) m (w + (-1 : R) • w') := rel_add hw hn
  have h0 : tW R m M K (w + (-1 : R) • w') hs = 0 := by
    rw [tW_eq_zero, cl_add hw hn, cl_smul _ hw', h, neg_one_smul, add_neg_cancel]
  rw [tW_add R m M K w _ hw hn, tW_smul R m M K (-1) w' hw', neg_one_smul,
    add_neg_eq_zero] at h0
  exact h0

def tF (K : KSet M)
    (v : (singularPair R (Frame.SA (m := m) K)).homology m) :
    (boundaryTargetK R (m+1) M).obj K :=
  tW R m M K (Classical.choose (cl_surj (Frame.SA (m := m) K) m v))
    (Classical.choose_spec (cl_surj (Frame.SA (m := m) K) m v)).1

theorem tF_cl (K : KSet M) (w : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) :
    tF R m M K (ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (Frame.SA (m := m) K) m w) =
      tW R m M K w hw :=
  tW_congr R m M K _ _ _ hw (Classical.choose_spec (cl_surj (Frame.SA (m := m) K) m _)).2

def tL (K : KSet M) : (singularPair R (Frame.SA (m := m) K)).homology m →ₗ[R]
    (boundaryTargetK R (m+1) M).obj K where
  toFun := tF R m M K
  map_add' a b := by
    obtain ⟨w, hw, rfl⟩ := cl_surj (Frame.SA (m := m) K) m a
    obtain ⟨w', hw', rfl⟩ := cl_surj (Frame.SA (m := m) K) m b
    rw [← cl_add hw hw', tF_cl R m M K _ (rel_add hw hw'), tF_cl R m M K w hw,
      tF_cl R m M K w' hw']
    exact tW_add R m M K w w' hw hw' _
  map_smul' r a := by
    obtain ⟨w, hw, rfl⟩ := cl_surj (Frame.SA (m := m) K) m a
    show tF R m M K (r • _) = r • tF R m M K _
    rw [← cl_smul r hw, tF_cl R m M K _ (rel_smul r hw), tF_cl R m M K w hw]
    exact tW_smul R m M K r w hw _

theorem tL_cl (K : KSet M) (w : singularChain R ↥(boundaryPoints (m+1) M) m)
    (hw : Rel R (Frame.SA (m := m) K) m w) :
    tL R m M K (ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (Frame.SA (m := m) K) m w) =
      tW R m M K w hw :=
  tF_cl R m M K w hw

theorem tL_bij (K : KSet M) : Function.Bijective (tL R m M K) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := cl_surj (Frame.SA (m := m) K) m v
    rw [tL_cl R m M K w hw, tW_eq_zero] at hv
    exact hv
  · intro z
    obtain ⟨c, hc, rfl⟩ := cls_surj (TB R m M K) 0 z
    suffices key : ∀ (c' : (SB R m M K).X 0) (hc' : (TB R m M K).d 0 (0+1) (tx R m M K c') = 0),
        ∃ a, tL R m M K a = cls (TB R m M K) 0 (tx R m M K c') hc' from key c hc
    intro c' hc
    have hd : (SB R m M K).d 0 1 c' = 0 := by
      have h := hc
      change (TB R m M K).d 0 1 (tx R m M K c') = 0 at h
      rw [t_d0] at h
      exact h
    obtain ⟨y, rfl⟩ := rg_surj (singularPair R (Frame.SA (m := m) K)) (mm m) 0 m Frame.h0 c'
    obtain ⟨w, rfl⟩ := pr_surj (R := R) (Frame.SA (m := m) K) m y
    have hw : Rel R (Frame.SA (m := m) K) m w :=
      rel_of_rg_d (Frame.SA (m := m) K) (mm m) 0 m Frame.h0 1 (by norm_num) w hd
    refine ⟨ImplicitAtlas.Full.GA.Impl.ReliefStalk.cl R (Frame.SA (m := m) K) m w, ?_⟩
    rw [tL_cl R m M K w hw]
    rfl

def tlam (K : KSet M) : (singularPair R (Frame.SA (m := m) K)).homology m ≃ₗ[R]
    (boundaryTargetK R (m+1) M).obj K :=
  LinearEquiv.ofBijective (tL R m M K) (tL_bij R m M K)

theorem tlam_res (K L : KSet M) (h : L.1 ⊆ K.1)
    (v : (singularPair R (Frame.SA (m := m) K)).homology m) :
    ((boundaryTargetK R (m+1) M).res K L h).hom (tlam R m M K v) =
      tlam R m M L (rs (Frame.SA (m := m) K) (Frame.SA (m := m) L)
        (compl_subset_compl.mpr (preimage_mono h)) m v) := by
  obtain ⟨w, hw, rfl⟩ := cl_surj (Frame.SA (m := m) K) m v
  have hwL : Rel R (Frame.SA (m := m) L) m w :=
    rel_mono (R := R) (compl_subset_compl.mpr (preimage_mono h)) hw
  rw [rs_cl _ hw]
  change ((boundaryTargetK R (m+1) M).res K L h).hom (tL R m M K _) = tL R m M L _
  rw [tL_cl R m M K w hw, tL_cl R m M L w hwL]
  have hφ : ((boundaryTargetComplex R (m+1) M).res K L h).f 0 (tx R m M K (tC R m M K w)) =
      tx R m M L (tC R m M L w) := by
    show ((supportPairK R (mm m) (subspaceFamily (boundaryPoints (m+1) M))).res K L h).f 0
      (tC R m M K w) = tC R m M L w
    refine (rg_map (singularPair R (Frame.SA (m := m) K)) (mm m) 0 m Frame.h0
      (C' := singularPair R (Frame.SA (m := m) L))
      (pairMap R (Frame.SA (m := m) K) (Frame.SA (m := m) L) (ContinuousMap.id _)
        (fun _ hy hyL => hy (h hyL))) _).trans ?_
    rw [pairMap_pr, push_id]
    rfl
  have hcl : (TB R m M L).d 0 (0+1)
      (((boundaryTargetComplex R (m+1) M).res K L h).f 0 (tx R m M K (tC R m M K w))) = 0 := by
    rw [hφ]
    exact t_cyc R m M L w hwL
  refine (cls_map ((boundaryTargetComplex R (m+1) M).res K L h) 0 _
    (t_cyc R m M K w hw) hcl).trans ?_
  exact cls_congr _ 0 _ _ hφ

theorem target_iso : Nonempty ((boundaryTargetK R (m+1) M).diagram ≅
    (boundaryOrientationK R (m+1) M).diagram) := by
  refine ⟨(NatIso.ofComponents (F := (boundaryOrientationK R (m+1) M).diagram)
    (G := (boundaryTargetK R (m+1) M).diagram)
    (fun K => (tlam R m M K.unop).toModuleIso) (fun {K L} i => ?_)).symm⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact (tlam_res R m M K.unop L.unop (leOfHom i.unop) v).symm

/-! ### The boundary map on stalks -/

theorem del_bij (x : M) (hx : x ∈ boundaryPoints (m+1) M) :
    Function.Bijective ((orientationBoundaryMap R (m+1) M).app
      (op ⟨{x}, isCompact_singleton⟩)).hom := by
  let K : KSet M := ⟨{x}, isCompact_singleton⟩
  let u := Frame.uK (m := m) (M := M) R K
  let φ := (objectwiseShiftArrow (coneProjK (subspacePairArrow R (m+1)
    (boundaryPoints (m+1) M))) (-1)).app K
  change Function.Bijective (HomologicalComplex.homologyMap φ 0).hom
  have hB := amb_acyclic R (m+1) M (mm m) hx
  have hmap : ∀ α β (hz : (shiftComplex (cone u) (-1)).d 0 (0+1) (sh0 u α β) = 0)
      (hz' : (TB R m M K).d 0 (0+1) (tx R m M K α) = 0),
      HomologicalComplex.homologyMap φ 0 (cls (shiftComplex (cone u) (-1)) 0 (sh0 u α β) hz) =
        cls (TB R m M K) 0 (tx R m M K α) hz' := by
    intro α β hz hz'
    exact cls_map φ 0 _ hz hz'
  have htd : ∀ (α : (SB R m M K).X 0), (SB R m M K).d 0 1 α = 0 →
      (TB R m M K).d 0 (0+1) (tx R m M K α) = 0 := by
    intro α h
    change (TB R m M K).d 0 1 (tx R m M K α) = 0
    rw [t_d0, h]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, hc, rfl⟩ := cls_surj (shiftComplex (cone u) (-1)) 0 z
    obtain ⟨α, β, rfl⟩ := sh0_surj u c
    obtain ⟨hα, hβ⟩ := (sh0_cocycle u α β).1 hc
    change HomologicalComplex.homologyMap φ 0 (cls _ 0 _ hc) = 0 at hz
    have hz' := (hmap α β hc (htd α hα)).symm.trans hz
    rw [cls_eq_zero _ (-1) 0 (by norm_num)] at hz'
    obtain ⟨a, ha⟩ := hz'
    let α' : (SB R m M K).X (-1) := a
    have ha' : (SB R m M K).d (-1) 0 α' = α := (t_dm R m M K α').symm.trans ha
    have hy : ((supportPairK R (mm m) (ambientFamily M)).obj K).d (-1) 0 (β + u.f (-1) α') = 0 := by
      rw [map_add, map_d, ha', add_comm]
      exact hβ
    obtain ⟨β', hβ'⟩ := hB (-2) (-1) 0 (by norm_num) (by norm_num) _ hy
    rw [cls_eq_zero _ (-1) 0 (by norm_num)]
    refine ⟨sh1 u α' (-β'), ?_⟩
    rw [sh_dm]
    refine congrArg₂ (sh0 u) ha' ?_
    rw [map_neg, hβ']
    abel
  · intro z
    obtain ⟨c, hc, rfl⟩ := cls_surj (TB R m M K) 0 z
    suffices key : ∀ (α : (SB R m M K).X 0) (hc' : (TB R m M K).d 0 (0+1) (tx R m M K α) = 0),
        ∃ a, HomologicalComplex.homologyMap φ 0 a = cls (TB R m M K) 0 (tx R m M K α) hc' from
      key c hc
    intro α hc
    have hα : (SB R m M K).d 0 1 α = 0 := by
      have h := hc
      change (TB R m M K).d 0 1 (tx R m M K α) = 0 at h
      rw [t_d0] at h
      exact h
    have hy : ((supportPairK R (mm m) (ambientFamily M)).obj K).d 0 1 (-(u.f 0 α)) = 0 := by
      rw [map_neg, map_d, hα, map_zero, neg_zero]
    obtain ⟨β, hβ⟩ := hB (-1) 0 1 (by norm_num) (by norm_num) _ hy
    have hz : (shiftComplex (cone u) (-1)).d 0 (0+1) (sh0 u α β) = 0 := by
      refine (sh0_cocycle u α β).2 ⟨hα, ?_⟩
      rw [hβ, add_neg_cancel]
    exact ⟨cls _ 0 _ hz, hmap α β hz hc⟩

/-! ### The target is a sheaf -/

theorem target_pureK : pureK (boundaryTargetComplex R (m+1) M) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R M _ (-1)
      (ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R M _ 1
        (subspace_homK R M _ _))
  · intro x i hi
    show Subsingleton ↥((shiftComplex (shiftComplex (SB R m M ⟨{x}, isCompact_singleton⟩) 1)
      (-1)).homology i)
    rw [subsingleton_shift_neg_one_iff, subsingleton_shift_homology_iff _ 1 (shiftSign_one R)]
    by_cases hx : x ∈ boundaryPoints (m+1) M
    · have e : (Subtype.val : boundaryPoints (m+1) M → M) ⁻¹' {x} = {⟨x, hx⟩} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
      show Subsingleton ↥(((regradeFunctor R (mm m)).obj (singularPair R
        ((Subtype.val : boundaryPoints (m+1) M → M) ⁻¹' {x})ᶜ)).homology (i-1+1))
      rw [e]
      refine regrade_sub R _ _ _ fun k hk => ?_
      exact ((N_local_models (R := R)
        (tame_boundary (m+1) M) hx).1
        ⟨hx, Set.univ, isOpen_univ, trivial, fun y hy => hy.2⟩).2 k (by
          unfold mm at hk
          omega)
    · have hx' : x ∈ interiorPoints (m+1) M := by
        by_contra h
        exact hx h
      have e : (Subtype.val : boundaryPoints (m+1) M → M) ⁻¹' {x} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact y.2 (h ▸ hx')
      show Subsingleton ↥(((regradeFunctor R (mm m)).obj (singularPair R
        ((Subtype.val : boundaryPoints (m+1) M → M) ⁻¹' {x})ᶜ)).homology (i-1+1))
      rw [e, Set.compl_empty]
      exact regrade_sub R _ _ _ fun k _ =>
        ImplicitAtlas.Full.HA.Impl.ReliefConvention.subsingleton_univ (R := R) k
  · have hsrcL := supportPair_lower R (mm m) (subspaceFamily (boundaryPoints (m+1) M)) (m+1)
      (charted_tame (m+1) M _ (tame_boundary (m+1) M))
      (fun K => K.2.isClosed.preimage continuous_subtype_val)
    obtain ⟨N0, h0⟩ := hsrcL
    intro x
    refine ⟨Set.univ, N0 - 2, isOpen_univ, trivial, fun K _ i hi => ?_⟩
    show Subsingleton ↥((shiftComplex (shiftComplex (SB R m M K) 1) (-1)).homology i)
    rw [subsingleton_shift_neg_one_iff, subsingleton_shift_homology_iff _ 1 (shiftSign_one R)]
    exact h0 K (i-1+1) (by omega)

theorem target_sheaf : CompactSheafCondition (boundaryTargetK R (m+1) M) :=
  compactSheaf_H0 R _ (target_pureK R m M)

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end
