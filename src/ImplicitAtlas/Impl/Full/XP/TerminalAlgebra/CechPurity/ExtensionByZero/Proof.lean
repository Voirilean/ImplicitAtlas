import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCompactStages

/-!
# Pardon, Lemma A.4.7: extension by zero preserves compactly supported Čech cohomology

For an open embedding `j : X → Y` of Hausdorff spaces the ambient map `extendAmbient` induces
an isomorphism `Ȟ^•_c(X; F) ≅ Ȟ^•_c(Y; j_!F)`.  Local compactness is not used: a compact
support `L ⊆ Y` is shrunk into finitely many compact pieces contained in members of the cover,
and the closures of small open neighbourhoods of these pieces meet `L` inside those members.
This produces a compact set of `X` supporting all the values of a given refined cochain.
-/

open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.XP.SheafImages
open scoped DirectSum

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.XP.CechExtensionByZero

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- A section of a sheaf which vanishes near every point of `U'` vanishes on `U'`. -/
theorem res_eq_zero_of_local (F : OpenModule R X) (hF : OpenSheafCondition F) {U U' : Opens X}
    (h : U' ≤ U) (s : F.obj U)
    (H : ∀ x ∈ U', ∃ (N : Opens X) (hN : N ≤ U), x ∈ N ∧ F.res U N hN s = 0) :
    F.res U U' h s = 0 := by
  choose N hN hx h0 using H
  let A := {x : X // x ∈ U'}
  let C : A → Opens X := fun a => N a.1 a.2 ⊓ U'
  have hsup : (⨆ a, C a) = U' := by
    apply le_antisymm (iSup_le fun a => inf_le_right)
    intro x hxU
    exact Opens.mem_iSup.2 ⟨⟨x, hxU⟩, hx x hxU, hxU⟩
  have hle : (⨆ a, C a) ≤ U := hsup.le.trans h
  have hzero : ∀ a, F.res U (C a) (inf_le_right.trans h) s = 0 := fun a => by
    have e := F.res_res_apply (hN a.1 a.2) (inf_le_left : C a ≤ N a.1 a.2) s
    have e0 : F.res (N a.1 a.2) (C a) inf_le_left (F.res U (N a.1 a.2) (hN a.1 a.2) s) = 0 :=
      (congrArg (F.res (N a.1 a.2) (C a) inf_le_left).hom (h0 a.1 a.2)).trans
        (map_zero (F.res _ _ _).hom)
    exact e.symm.trans e0
  have key : F.res U (⨆ a, C a) hle s = 0 := by
    obtain ⟨t, _, uniq⟩ := hF A C (fun _ => 0) (fun _ _ =>
      (map_zero (F.res _ _ _).hom).trans (map_zero (F.res _ _ _).hom).symm)
    have h1 : F.res U (⨆ a, C a) hle s = t := uniq _ fun a =>
      (F.res_res_apply hle (le_iSup C a) s).trans (hzero a)
    have h2 : (0 : F.obj (⨆ a, C a)) = t := uniq _ fun a => map_zero (F.res _ _ _).hom
    exact h1.trans h2.symm
  have e := F.res_res_apply hle hsup.ge s
  have e0 : F.res (⨆ a, C a) U' hsup.ge (F.res U (⨆ a, C a) hle s) = 0 :=
    (congrArg (F.res (⨆ a, C a) U' hsup.ge).hom key).trans (map_zero (F.res _ _ _).hom)
  exact e.symm.trans e0

theorem cechD_apply {Y : Type} [TopologicalSpace Y] (G : OpenModule R Y) (V : OpenCechCover Y)
    (p : ℕ) (c : CechCochains G V p) (t : Fin (p+2) → V.ι) :
    HA.cechD G V p c t = ∑ i : Fin (p+2), ((-1 : ℤ) ^ (i : ℕ)) •
      (G.res (cechPatch V (t ∘ i.succAbove)) (cechPatch V t)
        (cechPatch_le_comp V t i.succAbove)).hom (c (t ∘ i.succAbove)) := rfl

/-! ## The underlying cochains of supported cochains -/

section Supported

variable [T2Space Y] (G : OpenModule R Y) (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)

/-- Forget the support condition. -/
def valC (c : CechCochains (supportedModule G K) V p) : CechCochains G V p := fun t => (c t).1

theorem valC_d (c : CechCochains (supportedModule G K) V p) :
    valC G K V (p+1) (HA.cechD (supportedModule G K) V p c) = HA.cechD G V p (valC G K V p c) := by
  funext t
  refine (map_sum (supportedSections G (cechPatch V t) K).subtype _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_zsmul (supportedSections G (cechPatch V t) K).subtype _ _

theorem alt_val (c : CechCochains (supportedModule G K) V p) :
    c ∈ cechAlt (supportedModule G K) V p ↔ valC G K V p c ∈ cechAlt G V p := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun σ t => ?_⟩
    · exact congrArg Subtype.val (h.1 t ht)
    · exact congrArg Subtype.val (h.2 σ t)
  · intro h
    refine ⟨fun t ht => ?_, fun σ t => ?_⟩
    · exact Subtype.ext (h.1 t ht)
    · exact Subtype.ext (h.2 σ t)

theorem cocycle_val (c : CechCochains (supportedModule G K) V p) :
    c ∈ cechCocycles (supportedModule G K) V p ↔ valC G K V p c ∈ cechCocycles G V p := by
  have e : HA.cechD (supportedModule G K) V p c = 0 ↔ HA.cechD G V p (valC G K V p c) = 0 := by
    rw [← valC_d]
    constructor
    · intro h
      rw [h]
      rfl
    · intro h
      funext t
      exact Subtype.ext (congrFun h t)
  exact and_congr (alt_val G K V p c) e

/-- A supported section over an open set missing the support vanishes. -/
theorem supported_zero (U : Opens Y) (h : U ≤ removeCompact U K)
    (s : (supportedModule G K).obj U) : s = 0 := by
  apply Subtype.ext
  have hs : G.res U (removeCompact U K) (removeCompact_le U K) s.1 = 0 := s.2
  have e := G.res_res_apply (removeCompact_le U K) h s.1
  have e0 : G.res (removeCompact U K) U h (G.res U (removeCompact U K) (removeCompact_le U K) s.1)
      = 0 := (congrArg (G.res (removeCompact U K) U h).hom hs).trans (map_zero (G.res _ _ _).hom)
  exact (G.res_self_apply le_rfl s.1).symm.trans (e.symm.trans e0)

end Supported

/-! ## Cochains of the extension by zero -/

variable [T2Space X] [T2Space Y] {j : C(X, Y)} (hj : Topology.IsOpenEmbedding j)
  (F : OpenModule R X)

/-- The sections of `F` underlying a cochain of `j_!F`. -/
def secE (W : OpenCechCover Y) (p : ℕ) (c : CechCochains (extensionByZero j hj F) W p) :
    CechCochains F (W.comap j) p := fun t => (c t).1

theorem secE_d (W : OpenCechCover Y) (p : ℕ) (c : CechCochains (extensionByZero j hj F) W p) :
    secE hj F W (p+1) (HA.cechD (extensionByZero j hj F) W p c) =
      HA.cechD F (W.comap j) p (secE hj F W p c) := by
  funext t
  refine (map_sum (extensionSubmodule j F (cechPatch W t)).subtype _ _).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact map_zsmul (extensionSubmodule j F (cechPatch W t)).subtype _ _

theorem alt_secE (W : OpenCechCover Y) (p : ℕ) (c : CechCochains (extensionByZero j hj F) W p) :
    c ∈ cechAlt (extensionByZero j hj F) W p ↔ secE hj F W p c ∈ cechAlt F (W.comap j) p := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun σ t => ?_⟩
    · exact congrArg Subtype.val (h.1 t ht)
    · exact congrArg Subtype.val (h.2 σ t)
  · intro h
    refine ⟨fun t ht => ?_, fun σ t => ?_⟩
    · exact Subtype.ext (h.1 t ht)
    · exact Subtype.ext (h.2 σ t)

/-- The sections of `F` underlying a supported cochain of `j_!F`. -/
def sec (L : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) L) W p) :
    CechCochains F (W.comap j) p :=
  secE hj F W p (valC (extensionByZero j hj F) L W p c)

theorem sec_injective (L : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c c' : CechCochains (supportedModule (extensionByZero j hj F) L) W p)
    (h : sec hj F L W p c = sec hj F L W p c') : c = c' := by
  funext t
  exact Subtype.ext (Subtype.ext (congrFun h t))

theorem sec_d (L : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) L) W p) :
    sec hj F L W (p+1) (HA.cechD (supportedModule (extensionByZero j hj F) L) W p c) =
      HA.cechD F (W.comap j) p (sec hj F L W p c) := by
  unfold sec
  rw [valC_d, secE_d]

theorem sec_alt (L : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) L) W p) :
    c ∈ cechAlt (supportedModule (extensionByZero j hj F) L) W p ↔
      sec hj F L W p c ∈ cechAlt F (W.comap j) p :=
  (alt_val _ L W p c).trans (alt_secE hj F W p _)

theorem sec_supported (L : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) L) W p) (t : Fin (p+1) → W.ι)
    (hle : Opens.comap j (removeCompact (cechPatch W t) L) ≤ cechPatch (W.comap j) t) :
    F.res (cechPatch (W.comap j) t) (Opens.comap j (removeCompact (cechPatch W t) L)) hle
      (sec hj F L W p c t) = 0 :=
  congrArg Subtype.val (c t).2

theorem sec_near (L : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) L) W p) (t : Fin (p+1) → W.ι)
    (y : Y) (hy : y ∈ cechPatch W t) (hout : y ∉ Set.range j) :
    ∃ (N : Opens Y) (_ : N ≤ cechPatch W t)
      (h : Opens.comap j N ≤ cechPatch (W.comap j) t), y ∈ N ∧
      F.res (cechPatch (W.comap j) t) (Opens.comap j N) h (sec hj F L W p c t) = 0 := by
  obtain ⟨V, hyV, hV, hz⟩ := (c t).1.2 y hy hout
  exact ⟨V, hV, fun x hx => hV hx, hyV, hz⟩

/-- Strengthen the support condition of a cochain of `j_!F`. -/
def restrictSupport (L M : KSet Y) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) L) W p)
    (h : ∀ (t : Fin (p+1) → W.ι)
      (hle : Opens.comap j (removeCompact (cechPatch W t) M) ≤ cechPatch (W.comap j) t),
      F.res (cechPatch (W.comap j) t) (Opens.comap j (removeCompact (cechPatch W t) M)) hle
        (sec hj F L W p c t) = 0) :
    CechCochains (supportedModule (extensionByZero j hj F) M) W p :=
  fun t => ⟨(c t).1, Subtype.ext (h t (fun _ hx => hx.1))⟩

/-- A supported cochain of `j_!F` as a supported cochain of `F` on the preimage cover. -/
def toX (K : KSet X) (W : OpenCechCover Y) (p : ℕ)
    (c : CechCochains (supportedModule (extensionByZero j hj F) (imageK j K)) W p) :
    CechCochains (supportedModule F K) (W.comap j) p := fun t =>
  ⟨sec hj F (imageK j K) W p c t, by
    have h := sec_supported hj F (imageK j K) W p c t (fun _ hx => hx.1)
    have hle : removeCompact (cechPatch (W.comap j) t) K ≤
        Opens.comap j (removeCompact (cechPatch W t) (imageK j K)) := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      rintro ⟨x', hx', e⟩
      exact hx.2 (hj.toIsEmbedding.injective e ▸ hx')
    have e := F.res_res_apply (U := cechPatch (W.comap j) t)
      (V := Opens.comap j (removeCompact (cechPatch W t) (imageK j K)))
      (W := removeCompact (cechPatch (W.comap j) t) K) (fun _ hx => hx.1) hle
      (sec hj F (imageK j K) W p c t)
    refine e.symm.trans ?_
    exact (congrArg (F.res _ _ hle).hom h).trans (map_zero (F.res _ _ _).hom)⟩

/-! ## Shrinking a compact support into the open set -/

theorem shrink (hF : OpenSheafCondition F) (L : KSet Y) (W : OpenCechCover Y) :
    ∃ (W' : OpenCechCover Y) (g : CoverRefinement W W'), ∀ (q : ℕ)
      (c : CechCochains (supportedModule (extensionByZero j hj F) L) W q),
      ∃ M : KSet X, imageK j M ≤ L ∧
        ∀ (c' : CechCochains (supportedModule (extensionByZero j hj F) L) W' q),
        c' = cechMap (F := supportedModule (extensionByZero j hj F) L)
          (G := supportedModule (extensionByZero j hj F) L)
          (𝟙 (supportedModule (extensionByZero j hj F) L).diagram) g q c →
        ∀ (t : Fin (q+1) → W'.ι)
          (hle : Opens.comap j (removeCompact (cechPatch W' t) (imageK j M)) ≤
            cechPatch (W'.comap j) t),
          F.res (cechPatch (W'.comap j) t)
            (Opens.comap j (removeCompact (cechPatch W' t) (imageK j M))) hle
            (sec hj F L W' q c' t) = 0 := by
  classical
  haveI : R1Space Y := T2Space.r1Space
  obtain ⟨s, hs⟩ := L.2.elim_finite_subcover (fun a => (W.set a : Set Y)) (fun a => (W.set a).2)
    (fun y _ => Set.mem_iUnion.2 (W.covers y))
  obtain ⟨Kc, hKc, hKW, hKL⟩ := L.2.finite_compact_cover s (fun a => (W.set a : Set Y))
    (fun a _ => (W.set a).2) hs
  have sep : ∀ a : s, SeparatedNhds (Kc a.1) ((L : Set Y) \ (W.set a.1 : Set Y)) := fun a =>
    SeparatedNhds.of_isCompact_isCompact (hKc a.1) (L.2.diff (W.set a.1).2)
      (Set.disjoint_left.2 fun y hy h => h.2 (hKW a.1 hy))
  choose O O' hO hO' hKO hO'sub hdisj using sep
  let V : s → Opens Y := fun a => ⟨O a, hO a⟩ ⊓ W.set a.1
  have hcl : ∀ (a : s) (y : Y), y ∈ (L : Set Y) → y ∈ closure (V a : Set Y) → y ∈ W.set a.1 := by
    intro a y hyL hy
    refine Classical.byContradiction fun hyW => ?_
    have hyO' : y ∈ O' a := hO'sub a ⟨hyL, hyW⟩
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.1 hy (O' a) (hO' a) hyO'
    exact Set.disjoint_left.1 (hdisj a) hz.1 hz'
  let W' : OpenCechCover Y :=
    { ι := s ⊕ W.ι
      set := Sum.elim V (fun b => removeCompact (W.set b) L)
      covers := fun y => by
        by_cases hy : y ∈ (L : Set Y)
        · have hy' : y ∈ ⋃ i ∈ s, Kc i := by rw [← hKL]; exact hy
          obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.1 hy'
          exact ⟨Sum.inl ⟨a, ha⟩, hKO ⟨a, ha⟩ hya, hKW a hya⟩
        · obtain ⟨b, hb⟩ := W.covers y
          exact ⟨Sum.inr b, hb, hy⟩ }
  let g : CoverRefinement W W' :=
    ⟨Sum.elim (fun a => a.1) id, by
      rintro (a | b)
      · exact inf_le_right
      · exact removeCompact_le _ _⟩
  refine ⟨W', g, fun q c => ?_⟩
  let P : (Fin (q+1) → s) → Opens Y := fun u => cechPatch W (fun i => (u i).1)
  let Z : (Fin (q+1) → s) → Set (Opens Y) := fun u =>
    {N | N ≤ P u ∧ ∃ h : Opens.comap j N ≤ cechPatch (W.comap j) (fun i => (u i).1),
      F.res (cechPatch (W.comap j) (fun i => (u i).1)) (Opens.comap j N) h
        (sec hj F L W q c (fun i => (u i).1)) = 0}
  let C : (Fin (q+1) → s) → Set Y := fun u => (L : Set Y) ∩ ⋂ i, closure (V (u i) : Set Y)
  let M' : Set Y := ⋃ u, C u \ ((sSup (Z u) : Opens Y) : Set Y)
  have hC : ∀ u, IsCompact (C u) := fun u =>
    L.2.inter_right (isClosed_iInter fun _ => isClosed_closure)
  have hM' : IsCompact M' := isCompact_iUnion fun u => (hC u).diff (sSup (Z u)).2
  have hoff : ∀ u, removeCompact (P u) L ∈ Z u := fun u =>
    ⟨removeCompact_le _ _, fun _ hx => hx.1,
      sec_supported hj F L W q c (fun i => (u i).1) (fun _ hx => hx.1)⟩
  have hsub : M' ⊆ (L : Set Y) ∩ Set.range j := by
    intro y hy
    obtain ⟨u, hyC, hyZ⟩ := Set.mem_iUnion.1 hy
    refine ⟨hyC.1, ?_⟩
    refine Classical.byContradiction fun hout => ?_
    have hyP : y ∈ P u := fun i =>
      hcl (u i) y hyC.1 (Set.mem_iInter.1 hyC.2 i)
    obtain ⟨N, hN, h, hyN, hz⟩ :=
      sec_near hj F L W q c (fun i => (u i).1) y hyP hout
    exact hyZ (Opens.mem_sSup.2 ⟨N, ⟨hN, h, hz⟩, hyN⟩)
  have himg : j '' (j ⁻¹' M') = M' :=
    Set.image_preimage_eq_of_subset fun y hy => (hsub hy).2
  let M : KSet X := ⟨j ⁻¹' M', hj.toIsEmbedding.isCompact_iff.2 (by rw [himg]; exact hM')⟩
  have hML : imageK j M ≤ L := by
    show j '' (j ⁻¹' M') ⊆ (L : Set Y)
    rw [himg]
    exact fun y hy => (hsub hy).1
  have main : ∀ (t : Fin (q+1) → W'.ι) (U : Opens X)
      (hU : U ≤ cechPatch (W.comap j) (fun i => g.toFun (t i))),
      U ≤ Opens.comap j (removeCompact (cechPatch W' t) (imageK j M)) →
      F.res (cechPatch (W.comap j) (fun i => g.toFun (t i))) U hU
        (sec hj F L W q c (fun i => g.toFun (t i))) = 0 := ?_
  · refine ⟨M, hML, fun c' hc' t hle => ?_⟩
    have h1 : cechPatch (W'.comap j) t ≤ cechPatch (W.comap j) (fun i => g.toFun (t i)) :=
      fun x hx i => g.le (t i) (hx i)
    have e : sec hj F L W' q c' t =
        F.res (cechPatch (W.comap j) (fun i => g.toFun (t i))) (cechPatch (W'.comap j) t) h1
          (sec hj F L W q c (fun i => g.toFun (t i))) := by
      rw [hc']
      rfl
    rw [e]
    exact (F.res_res_apply h1 hle _).trans (main t _ (hle.trans h1) le_rfl)
  intro t U hU hUt
  by_cases h : ∃ i b, t i = Sum.inr b
  · obtain ⟨i, b, hib⟩ := h
    have hle₁ : Opens.comap j (removeCompact (cechPatch W (fun i => g.toFun (t i))) L) ≤
        cechPatch (W.comap j) (fun i => g.toFun (t i)) := fun _ hx => hx.1
    have hle₂ : U ≤ Opens.comap j (removeCompact (cechPatch W (fun i => g.toFun (t i))) L) := by
      intro x hx
      have hxP : j x ∈ cechPatch W' t := (hUt hx).1
      refine ⟨fun k => g.le (t k) (hxP k), ?_⟩
      have := hxP i
      rw [hib] at this
      exact this.2
    have e := F.res_res_apply hle₁ hle₂ (sec hj F L W q c (fun i => g.toFun (t i)))
    refine e.symm.trans ?_
    exact (congrArg (F.res _ U hle₂).hom
      (sec_supported hj F L W q c (fun i => g.toFun (t i)) hle₁)).trans (map_zero (F.res _ _ _).hom)
  · have hl : ∀ i, ∃ a : s, t i = Sum.inl a := by
      intro i
      cases hti : t i with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact absurd ⟨i, b, hti⟩ h
    choose u hu using hl
    obtain rfl : t = fun i => Sum.inl (u i) := funext hu
    refine res_eq_zero_of_local F hF hU _ fun x hx => ?_
    have hxP : j x ∈ cechPatch W' (fun i => (Sum.inl (u i) : W'.ι)) := (hUt hx).1
    have hxM : j x ∉ j '' (j ⁻¹' M') := (hUt hx).2
    have hxZ : j x ∈ sSup (Z u) := by
      refine Classical.byContradiction fun hn => ?_
      have hxL : j x ∈ (L : Set Y) := by
        refine Classical.byContradiction fun hxL => ?_
        have hxPu : j x ∈ P u := fun i => (hxP i).2
        exact hn (Opens.mem_sSup.2 ⟨_, hoff u, hxPu, hxL⟩)
      apply hxM
      rw [himg]
      refine Set.mem_iUnion.2 ⟨u, ⟨hxL, Set.mem_iInter.2 fun i => subset_closure ?_⟩, hn⟩
      exact hxP i
    obtain ⟨N, ⟨_, h, hz⟩, hxN⟩ := Opens.mem_sSup.1 hxZ
    exact ⟨Opens.comap j N, h, hxN, hz⟩

/-! ## The extension map on cochains -/

theorem extendCochain_some (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) (s : Fin (p+1) → V.ι)
    (h : Opens.comap j (cechPatch (V.extend hj K) (fun i => some (s i))) ≤ cechPatch V s) :
    secE hj F (V.extend hj K) p (valC (extensionByZero j hj F) (imageK j K) (V.extend hj K) p
        (extendCochain hj F K V p c)) (fun i => some (s i)) =
      F.res (cechPatch V s) (Opens.comap j (cechPatch (V.extend hj K) (fun i => some (s i)))) h
        (c s).1 := by
  have hs : ∀ i : Fin (p+1), (some (s i)).isSome = true := fun _ => rfl
  unfold secE valC extendCochain
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [dif_pos hs]
  rfl

theorem extendCochain_none (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) (u : Fin (p+1) → Option V.ι) (i : Fin (p+1))
    (h : u i = none) : extendCochain hj F K V p c u = 0 := by
  unfold extendCochain
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact dif_neg (fun H => by simpa [h] using H i)

theorem ext_sec_none (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) (u : Fin (p+1) → Option V.ι) (i : Fin (p+1))
    (h : u i = none) :
    sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c) u = 0 := by
  unfold sec secE valC
  rw [extendCochain_none hj F K V p c u i h]
  rfl

theorem ext_sec_res (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) (u : Fin (p+1) → Option V.ι)
    (s : Fin (p+1) → V.ι) (h : ∀ i, u i = some (s i)) (U : Opens X)
    (hU : U ≤ cechPatch ((V.extend hj K).comap j) u) (hU' : U ≤ cechPatch V s) :
    F.res (cechPatch ((V.extend hj K).comap j) u) U hU
        (sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c) u) =
      F.res (cechPatch V s) U hU' (c s).1 := by
  obtain rfl : u = fun i => some (s i) := funext h
  have hle : Opens.comap j (cechPatch (V.extend hj K) (fun i => some (s i))) ≤ cechPatch V s :=
    fun x hx i => extend_mem hj K V (some (s i)) rfl (hx i)
  have e : sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c)
      (fun i => some (s i)) = F.res (cechPatch V s) _ hle (c s).1 :=
    extendCochain_some hj F K V p c s hle
  exact (congrArg (F.res _ U hU).hom e).trans (F.res_res_apply hle hU (c s).1)

/-- A section supported in `K` vanishes on an open set missing `K`. -/
theorem vanish_off (K : KSet X) (U U' : Opens X) (h : U' ≤ U) (hK : ∀ x ∈ U', x ∉ (K : Set X))
    (s : (supportedModule F K).obj U) : F.res U U' h s.1 = 0 := by
  have hs : F.res U (removeCompact U K) (removeCompact_le U K) s.1 = 0 := s.2
  have hle : U' ≤ removeCompact U K := fun x hx => ⟨h hx, hK x hx⟩
  have e := F.res_res_apply (removeCompact_le U K) hle s.1
  refine e.symm.trans ?_
  exact (congrArg (F.res _ U' hle).hom hs).trans (map_zero (F.res _ _ _).hom)

theorem extend_alt (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) (hc : c ∈ cechAlt (supportedModule F K) V p) :
    extendCochain hj F K V p c ∈
      cechAlt (supportedModule (extensionByZero j hj F) (imageK j K)) (V.extend hj K) p := by
  classical
  rw [sec_alt]
  have hc' := (alt_val F K V p c).1 hc
  have hsome : ∀ u : Fin (p+1) → Option V.ι, (¬ ∃ i, u i = none) →
      ∃ s : Fin (p+1) → V.ι, ∀ i, u i = some (s i) := by
    intro u hu
    have : ∀ i, ∃ a, u i = some a := fun i =>
      Option.ne_none_iff_exists'.1 (fun h => hu ⟨i, h⟩)
    choose s hs using this
    exact ⟨s, hs⟩
  refine ⟨fun t ht => ?_, fun σ t => ?_⟩
  · by_cases h : ∃ i, t i = none
    · obtain ⟨i, hi⟩ := h
      exact ext_sec_none hj F K V p c t i hi
    · obtain ⟨s, hs⟩ := hsome t h
      have hs' : ¬ Function.Injective s := by
        intro hinj
        apply ht
        intro a b hab
        have hab' : t a = t b := hab
        rw [hs a, hs b] at hab'
        exact hinj (Option.some.inj hab')
      have hle : cechPatch ((V.extend hj K).comap j) t ≤ cechPatch V s := by
        intro x hx i
        have hx' : j x ∈ (V.extend hj K).set (t i) := hx i
        rw [hs i] at hx'
        exact extend_mem hj K V (some (s i)) rfl hx'
      have e := ext_sec_res hj F K V p c t s hs _ le_rfl hle
      refine (F.res_self_apply le_rfl _).symm.trans (e.trans ?_)
      have h0 : (c s).1 = 0 := hc'.1 s hs'
      exact (congrArg (F.res _ _ hle).hom h0).trans (map_zero (F.res _ _ _).hom)
  · by_cases h : ∃ i, t i = none
    · obtain ⟨i, hi⟩ := h
      have h1 : sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c) t = 0 :=
        ext_sec_none hj F K V p c t i hi
      have h2 : sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c) (t ∘ σ) = 0 :=
        ext_sec_none hj F K V p c (t ∘ σ) (σ.symm i)
          (show t (σ (σ.symm i)) = none by rw [σ.apply_symm_apply]; exact hi)
      rw [h1, h2, map_zero, smul_zero]
    · obtain ⟨s, hs⟩ := hsome t h
      have hle : cechPatch ((V.extend hj K).comap j) t ≤ cechPatch V s := by
        intro x hx i
        have hx' : j x ∈ (V.extend hj K).set (t i) := hx i
        rw [hs i] at hx'
        exact extend_mem hj K V (some (s i)) rfl hx'
      have hleσ : cechPatch V s ≤ cechPatch V (s ∘ σ) := cechPatch_le_comp V s σ
      have e1 := ext_sec_res hj F K V p c (t ∘ σ) (s ∘ σ) (fun i => hs (σ i))
        (cechPatch ((V.extend hj K).comap j) t)
        (cechPatch_le_comp ((V.extend hj K).comap j) t σ) (hle.trans hleσ)
      have e2 := ext_sec_res hj F K V p c t s hs _ le_rfl hle
      refine e1.trans ?_
      refine (F.res_res_apply hleσ hle (c (s ∘ σ)).1).symm.trans ?_
      have h3 : F.res (cechPatch V (s ∘ σ)) (cechPatch V s) hleσ (c (s ∘ σ)).1 =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (c s).1 := hc'.2 σ s
      refine (congrArg (F.res _ _ hle).hom h3).trans ?_
      refine (map_zsmul (F.res _ _ hle).hom _ _).trans ?_
      congr 1
      exact (e2.symm.trans (F.res_self_apply le_rfl _))

theorem extend_d (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) :
    HA.cechD (supportedModule (extensionByZero j hj F) (imageK j K)) (V.extend hj K) p
        (extendCochain hj F K V p c) =
      extendCochain hj F K V (p+1) (HA.cechD (supportedModule F K) V p c) := by
  classical
  apply sec_injective hj F
  rw [sec_d]
  funext t
  by_cases h : ∃ i, (t i : Option V.ι) = none
  · obtain ⟨i₀, hi₀⟩ := h
    refine Eq.trans ?_ (ext_sec_none hj F K V (p+1) _ t i₀ hi₀).symm
    rw [cechD_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine (congrArg (fun z => ((-1 : ℤ) ^ (i : ℕ)) • z) ?_).trans (smul_zero _)
    by_cases h' : ∃ k, (t ∘ i.succAbove) k = (none : Option V.ι)
    · obtain ⟨k, hk⟩ := h'
      have h0 := ext_sec_none hj F K V p c (t ∘ i.succAbove) k hk
      exact (congrArg (F.res _ _ _).hom h0).trans (map_zero (F.res _ _ _).hom)
    · have : ∀ k, ∃ a, (t ∘ i.succAbove) k = (some a : Option V.ι) := fun k =>
        Option.ne_none_iff_exists'.1 (fun h => h' ⟨k, h⟩)
      choose s hs using this
      have hle : cechPatch ((V.extend hj K).comap j) t ≤ cechPatch V s := by
        intro x hx k
        have hx' : j x ∈ (V.extend hj K).set ((t ∘ i.succAbove) k) := hx (i.succAbove k)
        rw [hs k] at hx'
        exact extend_mem hj K V (some (s k)) rfl hx'
      refine (ext_sec_res hj F K V p c (t ∘ i.succAbove) s hs _ _ hle).trans ?_
      refine vanish_off F K _ _ hle (fun x hx hxK => ?_) (c s)
      have hx' : j x ∈ (V.extend hj K).set (t i₀) := hx i₀
      rw [hi₀] at hx'
      exact hx'.2 ⟨x, hxK, rfl⟩
  · have : ∀ i, ∃ a, (t i : Option V.ι) = some a := fun i =>
      Option.ne_none_iff_exists'.1 (fun h' => h ⟨i, h'⟩)
    choose s hs using this
    have hle : cechPatch ((V.extend hj K).comap j) t ≤ cechPatch V s := by
      intro x hx i
      have hx' : j x ∈ (V.extend hj K).set (t i) := hx i
      rw [hs i] at hx'
      exact extend_mem hj K V (some (s i)) rfl hx'
    have rhs := ext_sec_res hj F K V (p+1) (HA.cechD (supportedModule F K) V p c) t s hs _ le_rfl hle
    refine Eq.trans ?_ (rhs.symm.trans (F.res_self_apply le_rfl _))
    have hd : (HA.cechD (supportedModule F K) V p c s).1 = HA.cechD F V p (valC F K V p c) s :=
      congrFun (valC_d F K V p c) s
    rw [hd, cechD_apply, cechD_apply]
    refine Eq.symm ((map_sum (F.res _ _ hle).hom _ _).trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (map_zsmul (F.res _ _ hle).hom _ _).trans ?_
    congr 1
    refine (F.res_res_apply _ hle _).trans ?_
    exact (ext_sec_res hj F K V p c (t ∘ i.succAbove) (s ∘ i.succAbove)
      (fun k => hs (i.succAbove k)) _ (cechPatch_le_comp ((V.extend hj K).comap j) t i.succAbove)
      (hle.trans (cechPatch_le_comp V s i.succAbove))).symm

theorem extend_cocycle (K : KSet X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p)
    (hc : c ∈ cechCocycles (supportedModule F K) V p) :
    extendCochain hj F K V p c ∈
      cechCocycles (supportedModule (extensionByZero j hj F) (imageK j K)) (V.extend hj K) p := by
  refine ⟨extend_alt hj F K V p c hc.1, LinearMap.mem_ker.2 ?_⟩
  rw [extend_d, LinearMap.mem_ker.1 hc.2, map_zero]

/-- The refinement of the extended covers induced by a refinement. -/
def extendRef (K : KSet X) {V W : OpenCechCover X} (f : CoverRefinement V W) :
    CoverRefinement (V.extend hj K) (W.extend hj K) where
  toFun o := Option.map f.toFun o
  le o := by
    cases o with
    | none => exact le_rfl
    | some b => exact Set.image_subset j (f.le b)

/-- Enlarging the compact set refines the extended cover. -/
def extendSupportRef {K L : KSet X} (h : K ≤ L) (V : OpenCechCover X) :
    CoverRefinement (V.extend hj K) (V.extend hj L) where
  toFun o := o
  le o := by
    cases o with
    | none =>
      intro y hy
      exact ⟨hy.1, fun hyK => hy.2 (Set.image_subset j (show K.1 ⊆ L.1 from h) hyK)⟩
    | some a => exact le_rfl

theorem extend_refine (K : KSet X) {V W : OpenCechCover X} (f : CoverRefinement V W) (p : ℕ)
    (c : CechCochains (supportedModule F K) V p) :
    extendCochain hj F K W p (cechMap (𝟙 (supportedModule F K).diagram) f p c) =
      cechMap (𝟙 (supportedModule (extensionByZero j hj F) (imageK j K)).diagram)
        (extendRef hj K f) p (extendCochain hj F K V p c) := by
  classical
  apply sec_injective hj F
  funext t
  have hT : cechPatch ((W.extend hj K).comap j) t ≤
      cechPatch ((V.extend hj K).comap j) ((extendRef hj K f).toFun ∘ t) :=
    fun x hx => cechPatch_refine (extendRef hj K f) t hx
  change sec hj F (imageK j K) (W.extend hj K) p
      (extendCochain hj F K W p (cechMap (𝟙 (supportedModule F K).diagram) f p c)) t =
    F.res _ _ hT (sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c)
      ((extendRef hj K f).toFun ∘ t))
  by_cases h : ∃ i, (t i : Option W.ι) = none
  · obtain ⟨i, hi⟩ := h
    rw [ext_sec_none hj F K W p _ t i hi,
      ext_sec_none hj F K V p c ((extendRef hj K f).toFun ∘ t) i
        (show Option.map f.toFun (t i) = none by rw [hi]; rfl), map_zero]
  · have : ∀ i, ∃ a, (t i : Option W.ι) = some a := fun i =>
      Option.ne_none_iff_exists'.1 (fun h' => h ⟨i, h'⟩)
    choose s hs using this
    have hle : cechPatch ((W.extend hj K).comap j) t ≤ cechPatch W s := by
      intro x hx i
      have hx' : j x ∈ (W.extend hj K).set (t i) := hx i
      rw [hs i] at hx'
      exact extend_mem hj K W (some (s i)) rfl hx'
    have lhs := ext_sec_res hj F K W p (cechMap (𝟙 (supportedModule F K).diagram) f p c) t s hs
      _ le_rfl hle
    have rhs := ext_sec_res hj F K V p c ((extendRef hj K f).toFun ∘ t) (f.toFun ∘ s)
      (fun i => show Option.map f.toFun (t i) = some (f.toFun (s i)) by rw [hs i]; rfl)
      _ hT (hle.trans (cechPatch_refine f s))
    refine (F.res_self_apply le_rfl _).symm.trans (lhs.trans (Eq.trans ?_ rhs.symm))
    exact F.res_res_apply (cechPatch_refine f s) hle (c (f.toFun ∘ s)).1

theorem extend_support {K L : KSet X} (h : K ≤ L) (hi : imageK j K ≤ imageK j L)
    (V : OpenCechCover X) (p : ℕ) (c : CechCochains (supportedModule F K) V p) :
    extendCochain hj F L V p (cechMap (supportedMono F h) (CoverRefinement.refl V) p c) =
      cechMap (supportedMono (extensionByZero j hj F) hi) (extendSupportRef hj h V) p
        (extendCochain hj F K V p c) := by
  classical
  apply sec_injective hj F
  funext t
  have hT : cechPatch ((V.extend hj L).comap j) t ≤ cechPatch ((V.extend hj K).comap j) t :=
    fun x hx => cechPatch_refine (extendSupportRef hj h V) t hx
  change sec hj F (imageK j L) (V.extend hj L) p
      (extendCochain hj F L V p (cechMap (supportedMono F h) (CoverRefinement.refl V) p c)) t =
    F.res _ _ hT (sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c) t)
  by_cases hn : ∃ i, (t i : Option V.ι) = none
  · obtain ⟨i, hi⟩ := hn
    rw [ext_sec_none hj F L V p _ t i hi]
    rw [show sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p c) t = 0 from
      ext_sec_none hj F K V p c t i hi, map_zero]
  · have : ∀ i, ∃ a, (t i : Option V.ι) = some a := fun i =>
      Option.ne_none_iff_exists'.1 (fun h' => hn ⟨i, h'⟩)
    choose s hs using this
    have hle : cechPatch ((V.extend hj L).comap j) t ≤ cechPatch V s := by
      intro x hx i
      have hx' : j x ∈ (V.extend hj L).set (t i) := hx i
      rw [hs i] at hx'
      exact extend_mem hj L V (some (s i)) rfl hx'
    have lhs := ext_sec_res hj F L V p
      (cechMap (supportedMono F h) (CoverRefinement.refl V) p c) t s hs _ le_rfl hle
    have rhs := ext_sec_res hj F K V p c t s hs _ hT hle
    refine (F.res_self_apply le_rfl _).symm.trans (lhs.trans (Eq.trans ?_ rhs.symm))
    exact congrArg (F.res _ _ hle).hom (F.res_self_apply le_rfl (c s).1)

open Classical in
theorem extendAmbient_lof (p : ℕ) (K : KSet X) (V : OpenCechCover X)
    (c : CechCochains (supportedModule F K) V p) :
    extendAmbient hj F p (finiteFiberCompactStageLof F p K V c) =
      finiteFiberCompactStageLof (extensionByZero j hj F) p (imageK j K) (V.extend hj K)
        (extendCochain hj F K V p c) := by
  unfold extendAmbient finiteFiberCompactStageLof
  erw [DirectSum.toModule_lof]
  rfl

theorem imageK_mono {K L : KSet X} (h : K ≤ L) : imageK j K ≤ imageK j L :=
  Set.image_subset j (show K.1 ⊆ L.1 from h)

theorem inducesMap (p : ℕ) :
    InducesMap (compactCechZ F p) (compactCechRel F p)
      (compactCechZ (extensionByZero j hj F) p) (compactCechRel (extensionByZero j hj F) p)
      (extendAmbient hj F p) := by
  have hZ : compactCechZ F p ≤
      (compactCechZ (extensionByZero j hj F) p).comap (extendAmbient hj F p) := by
    refine iSup_le fun KV => Submodule.map_le_iff_le_comap.2 fun z hz => ?_
    show extendAmbient hj F p (finiteFiberCompactStageLof F p KV.1 KV.2 z) ∈
      compactCechZ (extensionByZero j hj F) p
    rw [extendAmbient_lof]
    exact Submodule.mem_iSup_of_mem (imageK j KV.1, KV.2.extend hj KV.1)
      (Submodule.mem_map_of_mem (extend_cocycle hj F KV.1 KV.2 p z hz))
  have hB : compactCechRel F p ≤
      (compactCechRel (extensionByZero j hj F) p).comap (extendAmbient hj F p) := by
    refine sup_le (iSup_le fun KV => Submodule.map_le_iff_le_comap.2 fun z hz => ?_)
      (Submodule.span_le.2 ?_)
    · show extendAmbient hj F p (finiteFiberCompactStageLof F p KV.1 KV.2 z) ∈
        compactCechRel (extensionByZero j hj F) p
      rw [extendAmbient_lof]
      refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem
        (imageK j KV.1, KV.2.extend hj KV.1) (Submodule.mem_map_of_mem ?_))
      cases p with
      | zero =>
        have hz0 : z = 0 := (Submodule.mem_bot R).1 hz
        rw [hz0, map_zero]
        exact zero_mem _
      | succ q =>
        obtain ⟨c, hc, rfl⟩ := hz
        exact ⟨extendCochain hj F KV.1 KV.2 q c, extend_alt hj F KV.1 KV.2 q c hc,
          extend_d hj F KV.1 KV.2 q c⟩
    · rintro y (⟨K, V, W, f, z, hz, rfl⟩ | ⟨K, L, h, V, z, hz, rfl⟩)
      · show extendAmbient hj F p
            (finiteFiberCompactStageLof F p K W
                (cechMap (𝟙 (supportedModule F K).diagram) f p z) -
              finiteFiberCompactStageLof F p K V z) ∈
          compactCechRel (extensionByZero j hj F) p
        rw [map_sub, extendAmbient_lof, extendAmbient_lof, extend_refine]
        exact compact_refine_rel (extensionByZero j hj F) p (imageK j K) (extendRef hj K f)
          (extend_cocycle hj F K V p z hz)
      · show extendAmbient hj F p
            (finiteFiberCompactStageLof F p L V
                (cechMap (supportedMono F h) (CoverRefinement.refl V) p z) -
              finiteFiberCompactStageLof F p K V z) ∈
          compactCechRel (extensionByZero j hj F) p
        rw [map_sub, extendAmbient_lof, extendAmbient_lof,
          extend_support hj F h (imageK_mono h)]
        exact compact_push_rel (extensionByZero j hj F) p (imageK_mono h)
          (extendSupportRef hj h V) (extend_cocycle hj F K V p z hz)
  exact ⟨fun z hz => hZ hz, fun b hb => hB hb⟩

theorem surj (hF : OpenSheafCondition F) (p : ℕ)
    (b : CompactCechAmbient (extensionByZero j hj F) p)
    (hb : b ∈ compactCechZ (extensionByZero j hj F) p) :
    ∃ a ∈ compactCechZ F p,
      extendAmbient hj F p a - b ∈ compactCechRel (extensionByZero j hj F) p := by
  classical
  obtain ⟨L, W, w, hw, hbw⟩ := finiteFiber_compact_stage_rep (extensionByZero j hj F) p b hb
  obtain ⟨W', g, H⟩ := shrink hj F hF L W
  obtain ⟨M, hM, hvan⟩ := H p w
  set w' := cechMap (𝟙 (supportedModule (extensionByZero j hj F) L).diagram) g p w with hw'def
  have hw' : w' ∈ cechCocycles (supportedModule (extensionByZero j hj F) L) W' p :=
    stage_cocycle_hom _ g p hw
  set wM := restrictSupport hj F L (imageK j M) W' p w' (hvan w' hw'def) with hwMdef
  have hwM : wM ∈ cechCocycles (supportedModule (extensionByZero j hj F) (imageK j M)) W' p :=
    (cocycle_val _ _ _ _ _).2
      ((cocycle_val (extensionByZero j hj F) L W' p w').1 hw')
  set x := toX hj F M W' p wM with hxdef
  have hx : x ∈ cechCocycles (supportedModule F M) (W'.comap j) p := by
    rw [cocycle_val]
    have h1 := (cocycle_val (extensionByZero j hj F) (imageK j M) W' p wM).1 hwM
    refine ⟨(alt_secE hj F W' p _).1 h1.1, LinearMap.mem_ker.2 ?_⟩
    have h2 : HA.cechD F (W'.comap j) p (secE hj F W' p
        (valC (extensionByZero j hj F) (imageK j M) W' p wM)) = 0 := by
      rw [← secE_d, LinearMap.mem_ker.1 h1.2]
      rfl
    exact h2
  refine ⟨finiteFiberCompactStageLof F p M (W'.comap j) x,
    Submodule.mem_iSup_of_mem (M, W'.comap j) (Submodule.mem_map_of_mem hx), ?_⟩
  let Z : OpenCechCover Y :=
    { ι := W'.ι ⊕ W'.ι
      set := Sum.elim (fun b => W'.set b ⊓ ⟨Set.range j, hj.isOpen_range⟩)
        (fun b => removeCompact (W'.set b) (imageK j M))
      covers := fun y => by
        obtain ⟨b, hb⟩ := W'.covers y
        by_cases hy : y ∈ j '' M.1
        · obtain ⟨x, _, rfl⟩ := hy
          exact ⟨Sum.inl b, hb, ⟨x, rfl⟩⟩
        · exact ⟨Sum.inr b, hb, hy⟩ }
  let r1 : CoverRefinement W' Z := ⟨Sum.elim id id, by
    rintro (b | b)
    · exact inf_le_left
    · exact removeCompact_le _ _⟩
  let r2 : CoverRefinement ((W'.comap j).extend hj M) Z := ⟨Sum.elim some (fun _ => none), by
    rintro (b | b)
    · intro y hy
      obtain ⟨hyb, x, rfl⟩ := hy
      exact ⟨x, hyb, rfl⟩
    · intro y hy
      exact ⟨trivial, hy.2⟩⟩
  have key : cechMap (𝟙 (supportedModule (extensionByZero j hj F) (imageK j M)).diagram) r1 p wM =
      cechMap (𝟙 (supportedModule (extensionByZero j hj F) (imageK j M)).diagram) r2 p
        (extendCochain hj F M (W'.comap j) p x) := by
    funext t
    by_cases h : ∃ i b, t i = Sum.inr b
    · obtain ⟨i, b, hib⟩ := h
      have hd : cechPatch Z t ≤ removeCompact (cechPatch Z t) (imageK j M) := by
        intro y hy
        refine ⟨hy, ?_⟩
        have := hy i
        rw [hib] at this
        exact this.2
      exact (supported_zero _ _ _ hd _).trans (supported_zero _ _ _ hd _).symm
    · have hl : ∀ i, ∃ a : W'.ι, t i = Sum.inl a := by
        intro i
        cases hti : t i with
        | inl a => exact ⟨a, rfl⟩
        | inr b => exact absurd ⟨i, b, hti⟩ h
      choose s hs using hl
      obtain rfl : t = fun i => Sum.inl (s i) := funext hs
      apply Subtype.ext
      apply Subtype.ext
      have h1 : cechPatch (Z.comap j) (fun i => (Sum.inl (s i) : Z.ι)) ≤
          cechPatch (W'.comap j) s := fun x hx i => r1.le (Sum.inl (s i)) (hx i)
      have h2 : cechPatch (Z.comap j) (fun i => (Sum.inl (s i) : Z.ι)) ≤
          cechPatch (((W'.comap j).extend hj M).comap j) (fun i => some (s i)) :=
        fun x hx i => r2.le (Sum.inl (s i)) (hx i)
      change F.res _ _ h1 (sec hj F (imageK j M) W' p wM s) =
        F.res _ _ h2 (sec hj F (imageK j M) ((W'.comap j).extend hj M) p
          (extendCochain hj F M (W'.comap j) p x) (fun i => some (s i)))
      exact (ext_sec_res hj F M (W'.comap j) p x (fun i => some (s i)) s (fun _ => rfl) _ h2
        h1).symm
  have k1 := compact_refine_rel (extensionByZero j hj F) p (imageK j M) r1 hwM
  have k2 := compact_refine_rel (extensionByZero j hj F) p (imageK j M) r2
    (extend_cocycle hj F M (W'.comap j) p x hx)
  rw [key] at k1
  have k3 := compact_support_rel (extensionByZero j hj F) p hM W' hwM
  have e3 : cechMap (supportedMono (extensionByZero j hj F) hM) (CoverRefinement.refl W') p wM =
      w' := by
    funext t
    apply Subtype.ext
    exact (extensionByZero j hj F).res_self_apply le_rfl (w' t).1
  rw [e3] at k3
  have k4 := compact_refine_rel (extensionByZero j hj F) p L g hw
  rw [← hw'def] at k4
  have key' := sub_mem (add_mem (sub_mem (sub_mem k1 k2) k3) k4) hbw
  refine (congrArg (· ∈ compactCechRel (extensionByZero j hj F) p) ?_).mp key'
  rw [extendAmbient_lof]
  abel

theorem inj (hF : OpenSheafCondition F) (p : ℕ) (a : CompactCechAmbient F p)
    (ha : a ∈ compactCechZ F p)
    (h : extendAmbient hj F p a ∈ compactCechRel (extensionByZero j hj F) p) :
    a ∈ compactCechRel F p := by
  classical
  obtain ⟨K, V, z, hz, haz⟩ := finiteFiber_compact_stage_rep F p a ha
  suffices hg : finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p by
    have := add_mem haz hg
    rwa [sub_add_cancel] at this
  have h1 : finiteFiberCompactStageLof (extensionByZero j hj F) p (imageK j K) (V.extend hj K)
      (extendCochain hj F K V p z) ∈ compactCechRel (extensionByZero j hj F) p := by
    have h2 := (inducesMap hj F p).2 _ haz
    rw [map_sub, extendAmbient_lof] at h2
    have := sub_mem h h2
    rwa [sub_sub_cancel] at this
  obtain ⟨L, hKL, W, r, hr⟩ := (finiteFiber_compact_stage_zero (extensionByZero j hj F) p _ _ _
    (extend_cocycle hj F K V p z hz)).1 h1
  obtain ⟨W', g, H⟩ := shrink hj F hF L W
  set y := cechMap (supportedMono (extensionByZero j hj F) hKL) r p (extendCochain hj F K V p z)
    with hy
  let Z : OpenCechCover X :=
    { ι := W'.ι × V.ι
      set := fun ba => Opens.comap j (W'.set ba.1) ⊓ V.set ba.2
      covers := fun x => by
        obtain ⟨b, hb⟩ := W'.covers (j x)
        obtain ⟨a, ha⟩ := V.covers x
        exact ⟨(b, a), hb, ha⟩ }
  have hV : ∀ ba : W'.ι × V.ι, Z.set ba ≤ V.set ((r.toFun (g.toFun ba.1)).getD ba.2) := by
    rintro ⟨b, a⟩ x ⟨hb, ha⟩
    have hW : j x ∈ W.set (g.toFun b) := g.le b hb
    have hE := r.le (g.toFun b) hW
    cases hrb : r.toFun (g.toFun b) with
    | none => simpa [hrb] using ha
    | some a' =>
      rw [hrb] at hE
      obtain ⟨x', hx', e⟩ := hE
      have hxx : x' = x := hj.toIsEmbedding.injective e
      subst hxx
      simpa [hrb] using hx'
  let s2 : CoverRefinement V Z := ⟨fun ba => (r.toFun (g.toFun ba.1)).getD ba.2, hV⟩
  let s1 : CoverRefinement (W'.comap j) Z := ⟨Prod.fst, fun _ => inf_le_left⟩
  have key : ∀ t : Fin (p+1) → Z.ι,
      ∀ (hW : cechPatch Z t ≤ cechPatch (W.comap j) (fun i => g.toFun (t i).1)),
      F.res (cechPatch V (s2.toFun ∘ t)) (cechPatch Z t) (cechPatch_refine s2 t)
          (z (s2.toFun ∘ t)).1 =
        F.res (cechPatch (W.comap j) (fun i => g.toFun (t i).1)) (cechPatch Z t) hW
          (sec hj F L W p y (fun i => g.toFun (t i).1)) := by
    intro t hW
    set u : Fin (p+1) → Option V.ι := fun i => r.toFun (g.toFun (t i).1) with hu
    have hWE : cechPatch (W.comap j) (fun i => g.toFun (t i).1) ≤
        cechPatch ((V.extend hj K).comap j) u :=
      fun x hx => cechPatch_refine r (fun i => g.toFun (t i).1) hx
    have ey : sec hj F L W p y (fun i => g.toFun (t i).1) =
        F.res (cechPatch ((V.extend hj K).comap j) u)
          (cechPatch (W.comap j) (fun i => g.toFun (t i).1)) hWE
          (sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p z) u) := rfl
    rw [ey]
    refine Eq.trans ?_ (F.res_res_apply hWE hW _).symm
    by_cases hn : ∃ i, u i = none
    · obtain ⟨i, hi⟩ := hn
      rw [show sec hj F (imageK j K) (V.extend hj K) p (extendCochain hj F K V p z) u = 0 from
        ext_sec_none hj F K V p z u i hi, map_zero]
      refine vanish_off F K _ _ (cechPatch_refine s2 t) (fun x hx hxK => ?_) (z (s2.toFun ∘ t))
      have hxW : j x ∈ W.set (g.toFun (t i).1) := hW hx i
      have hxE : j x ∈ (V.extend hj K).set (u i) := r.le _ hxW
      rw [hi] at hxE
      exact hxE.2 ⟨x, hxK, rfl⟩
    · have : ∀ i, u i = some (s2.toFun (t i)) := by
        intro i
        obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.1 (fun h' => hn ⟨i, h'⟩)
        rw [ha']
        refine congrArg some ?_
        show a' = (u i).getD (t i).2
        rw [ha']
        rfl
      exact (ext_sec_res hj F K V p z u (s2.toFun ∘ t) this _ (hW.trans hWE)
        (cechPatch_refine s2 t)).symm
  have hW : ∀ {n : ℕ} (t : Fin n → Z.ι),
      cechPatch Z t ≤ cechPatch (W.comap j) (fun i => g.toFun (t i).1) := by
    intro n t x hx i
    exact g.le _ (hx i).1
  refine (finiteFiber_compact_stage_zero F p K V z hz).2 ?_
  cases p with
  | zero =>
    refine ⟨K, le_rfl, Z, s2, ?_⟩
    have hy0 : y = 0 := (Submodule.mem_bot R).1 hr
    have : cechMap (supportedMono F (le_rfl : K ≤ K)) s2 0 z = 0 := by
      funext t
      apply Subtype.ext
      refine (key t (hW t)).trans ?_
      rw [show sec hj F L W 0 y (fun i => g.toFun (t i).1) = 0 by rw [hy0]; rfl, map_zero]
      rfl
    rw [this]
    exact zero_mem _
  | succ q =>
    obtain ⟨b, hb, hby⟩ := hr
    obtain ⟨M₁, hM₁, hvan⟩ := H q b
    let M : KSet X := ⟨K.1 ∪ M₁.1, K.2.union M₁.2⟩
    have hKM : K ≤ M := show K.1 ⊆ K.1 ∪ M₁.1 from Set.subset_union_left
    have hM₁M : imageK j M₁ ≤ imageK j M :=
      imageK_mono (show M₁.1 ⊆ K.1 ∪ M₁.1 from Set.subset_union_right)
    have hML : imageK j M ≤ L := by
      show j '' (K.1 ∪ M₁.1) ⊆ (L : Set Y)
      rw [Set.image_union]
      exact Set.union_subset (show j '' K.1 ⊆ L.1 from hKL) hM₁
    set b' := cechMap (𝟙 (supportedModule (extensionByZero j hj F) L).diagram) g q b with hb'def
    have hb' : b' ∈ cechAlt (supportedModule (extensionByZero j hj F) L) W' q :=
      (finiteFiber_cechMap _ g q).1 b hb
    have hvan' : ∀ (t : Fin (q+1) → W'.ι)
        (hle : Opens.comap j (removeCompact (cechPatch W' t) (imageK j M)) ≤
          cechPatch (W'.comap j) t),
        F.res (cechPatch (W'.comap j) t)
          (Opens.comap j (removeCompact (cechPatch W' t) (imageK j M))) hle
          (sec hj F L W' q b' t) = 0 := by
      intro t hle
      have h2 : Opens.comap j (removeCompact (cechPatch W' t) (imageK j M)) ≤
          Opens.comap j (removeCompact (cechPatch W' t) (imageK j M₁)) :=
        fun x hx => removeCompact_anti hM₁M _ hx
      have h3 : Opens.comap j (removeCompact (cechPatch W' t) (imageK j M₁)) ≤
          cechPatch (W'.comap j) t := fun x hx => hx.1
      refine (F.res_res_apply h3 h2 _).symm.trans ?_
      exact (congrArg (F.res _ _ h2).hom (hvan b' hb'def t h3)).trans
        (map_zero (F.res _ _ _).hom)
    set bM := restrictSupport hj F L (imageK j M) W' q b' hvan' with hbMdef
    have hbM : bM ∈ cechAlt (supportedModule (extensionByZero j hj F) (imageK j M)) W' q :=
      (alt_val _ _ _ _ _).2 ((alt_val (extensionByZero j hj F) L W' q b').1 hb')
    set bX := toX hj F M W' q bM with hbXdef
    have hbX : bX ∈ cechAlt (supportedModule F M) (W'.comap j) q :=
      (alt_val _ _ _ _ _).2 ((sec_alt hj F (imageK j M) W' q bM).1 hbM)
    refine ⟨M, hKM, Z, s2,
      cechMap (𝟙 (supportedModule F M).diagram) s1 q bX,
      (finiteFiber_cechMap _ s1 q).1 bX hbX, ?_⟩
    funext t
    apply Subtype.ext
    let gX : CoverRefinement (W.comap j) (W'.comap j) := ⟨g.toFun, fun b x hx => g.le b hx⟩
    have e1 : valC F M Z (q+1) (HA.cechD (supportedModule F M) Z q
          (cechMap (𝟙 (supportedModule F M).diagram) s1 q bX)) =
        cechMap (𝟙 F.diagram) s1 (q+1) (HA.cechD F (W'.comap j) q (valC F M (W'.comap j) q bX)) := by
      rw [valC_d]
      exact (finiteFiber_cechMap (𝟙 F.diagram) s1 q).2 (valC F M (W'.comap j) q bX)
    have e2 : valC F M (W'.comap j) q bX = cechMap (𝟙 F.diagram) gX q (sec hj F L W q b) := rfl
    have e3 : HA.cechD F (W'.comap j) q (valC F M (W'.comap j) q bX) =
        cechMap (𝟙 F.diagram) gX (q+1) (sec hj F L W (q+1) y) := by
      rw [e2, (finiteFiber_cechMap (𝟙 F.diagram) gX q).2, ← sec_d, hby]
    rw [e3] at e1
    refine (congrFun e1 t).trans ?_
    have h1 : cechPatch Z t ≤ cechPatch (W'.comap j) (fun i => (t i).1) :=
      fun x hx => cechPatch_refine s1 t hx
    have h2 : cechPatch (W'.comap j) (fun i => (t i).1) ≤
        cechPatch (W.comap j) (fun i => g.toFun (t i).1) :=
      fun x hx => cechPatch_refine gX (fun i => (t i).1) hx
    change F.res _ _ h1 (F.res _ _ h2 (sec hj F L W (q+1) y (fun i => g.toFun (t i).1))) = _
    refine (F.res_res_apply h2 h1 _).trans ?_
    exact (key t (hW t)).symm

theorem inducesIso_of {R : Type} {P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] {Z B : Submodule R P} {Z' B' : Submodule R Q}
    (g : P →ₗ[R] Q) (h : InducesMap Z B Z' B' g)
    (inj : ∀ b ∈ Z, g b ∈ B' → b ∈ B)
    (surj : ∀ a ∈ Z', ∃ b ∈ Z, g b - a ∈ B') :
    InducesIso Z B Z' B' g := by
  refine ⟨h, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x => ?_
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro hx
    have h0 : (Submodule.Quotient.mk (⟨g b, h.1 b hb⟩ : Z') : Z' ⧸ B'.comap Z'.subtype) = 0 := hx
    have h1 : (⟨g b, h.1 b hb⟩ : Z') ∈ B'.comap Z'.subtype := (Submodule.Quotient.mk_eq_zero _).1 h0
    exact (Submodule.Quotient.mk_eq_zero _).2 (inj b hb h1)
  · intro y
    obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b, hb, e⟩ := surj a ha
    exact ⟨Submodule.Quotient.mk ⟨b, hb⟩, (Submodule.Quotient.eq _).2 e⟩

end ImplicitAtlas.Full.XP.CechExtensionByZero

namespace ImplicitAtlas.Full.XP

open CechExtensionByZero

/-- **Pardon, Lemma A.4.7**: extension by zero along an open embedding induces an isomorphism on
compactly supported Čech cohomology. -/
theorem cech_extension_by_zero {R X Y : Type} [CommRing R] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] {j : C(X, Y)}
    (hj : Topology.IsOpenEmbedding j) (F : OpenModule R X) :
    ExtensionByZeroStatement (j := j) (hj := hj) (F := F) := by
  intro hF p
  exact CechExtensionByZero.inducesIso_of _ (inducesMap hj F p) (inj hj F hF p) (surj hj F hF p)

end ImplicitAtlas.Full.XP
end
