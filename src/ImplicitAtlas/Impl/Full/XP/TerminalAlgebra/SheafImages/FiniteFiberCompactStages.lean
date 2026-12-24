import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberOrdinaryStages

/-!
# Representatives and the vanishing criterion for compactly supported Čech cohomology

Pardon, Appendix A.4.3 and A.4.8: every class of `Ȟ^p_c` is represented by one compact support and
one cover, and it vanishes if and only if, after enlarging the support and refining the cover, the
cocycle becomes a coboundary.
-/

open CategoryTheory TopologicalSpace Opposite Filter
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Composite of a coefficient map and a refinement, twice. -/
theorem stage_cechMap_trans {F G H : OpenModule R X} (u : F.Hom G) (v : G.Hom H) (w : F.Hom H)
    (hw : ∀ (U : (Opens X)ᵒᵖ) x, (w.app U).hom x = (v.app U).hom ((u.app U).hom x))
    {A B C : OpenCechCover X} (f : CoverRefinement A B) (g : CoverRefinement B C) (p : ℕ)
    (z : CechCochains F A p) :
    cechMap v g p (cechMap u f p z) = cechMap w (stageCompRef f g) p z := by
  funext t
  exact (congrArg (H.res _ _ _).hom (ModuleDiagram.hom_res_apply v _ _)).trans
    ((H.res_res_apply _ _ _).trans (congrArg (H.res _ _ _).hom (hw _ _).symm))

theorem stage_cocycle_hom {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ) {z : CechCochains F V p} (hz : z ∈ cechCocycles F V p) :
    cechMap u r p z ∈ cechCocycles G W p := by
  have h := finiteFiber_cechMap u r p
  refine ⟨h.1 z hz.1, ?_⟩
  have hz2 : ImplicitAtlas.Full.HA.cechD F V p z = 0 := hz.2
  show ImplicitAtlas.Full.HA.cechD G W p (cechMap u r p z) = 0
  rw [h.2 z, hz2, map_zero]

theorem stage_coboundary_hom {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ) {z : CechCochains F V p}
    (hz : z ∈ cechCoboundaries F V p) : cechMap u r p z ∈ cechCoboundaries G W p := by
  cases p with
  | zero =>
    have hz' : z ∈ (⊥ : Submodule R (CechCochains F V 0)) := hz
    rw [(Submodule.mem_bot R).1 hz', map_zero]
    exact zero_mem _
  | succ p =>
    obtain ⟨b, hb, rfl⟩ := hz
    have h := finiteFiber_cechMap u r p
    exact ⟨cechMap u r p b, h.1 b hb, h.2 b⟩

variable [T2Space X]

/-- The summand of the ambient direct sum belonging to one support and one cover. -/
def finiteFiberCompactStageLof (F : OpenModule R X) (p : ℕ) (K : KSet X) (V : OpenCechCover X) :
    CechCochains (supportedModule F K) V p →ₗ[R] CompactCechAmbient F p :=
  DirectSum.lof R (KSet X × OpenCechCover X)
    (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (K, V)

theorem compact_refine_rel (F : OpenModule R X) (p : ℕ) (K : KSet X) {V W : OpenCechCover X}
    (f : CoverRefinement V W) {z : CechCochains (supportedModule F K) V p}
    (hz : z ∈ cechCocycles (supportedModule F K) V p) :
    finiteFiberCompactStageLof F p K W (cechMap (𝟙 (supportedModule F K).diagram) f p z) -
      finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p :=
  Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨K, V, W, f, z, hz, rfl⟩))

theorem compact_support_rel (F : OpenModule R X) (p : ℕ) {K L : KSet X} (h : K ≤ L)
    (V : OpenCechCover X) {z : CechCochains (supportedModule F K) V p}
    (hz : z ∈ cechCocycles (supportedModule F K) V p) :
    finiteFiberCompactStageLof F p L V
        (cechMap (supportedMono F h) (CoverRefinement.refl V) p z) -
      finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p :=
  Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨K, L, h, V, z, hz, rfl⟩))

theorem compact_push_rel (F : OpenModule R X) (p : ℕ) {K L : KSet X} (h : K ≤ L)
    {V W : OpenCechCover X} (r : CoverRefinement V W)
    {z : CechCochains (supportedModule F K) V p}
    (hz : z ∈ cechCocycles (supportedModule F K) V p) :
    finiteFiberCompactStageLof F p L W (cechMap (supportedMono F h) r p z) -
      finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p := by
  have hy := stage_cocycle_hom (supportedMono F h) (CoverRefinement.refl V) p hz
  have e : cechMap (𝟙 (supportedModule F L).diagram) r p
      (cechMap (supportedMono F h) (CoverRefinement.refl V) p z) =
        cechMap (supportedMono F h) r p z :=
    stage_cechMap_trans (supportedMono F h) (𝟙 (supportedModule F L).diagram)
      (supportedMono F h) (fun _ _ => rfl) (CoverRefinement.refl V) r p z
  have k := add_mem (compact_refine_rel F p L r hy) (compact_support_rel F p h V hz)
  rwa [e, sub_add_sub_cancel] at k

/-- Every class is represented by one compact support and one cover. -/
theorem finiteFiber_compact_stage_rep (F : OpenModule R X) (p : ℕ) (a : CompactCechAmbient F p)
    (ha : a ∈ compactCechZ F p) :
    ∃ (K : KSet X) (V : OpenCechCover X) (z : CechCochains (supportedModule F K) V p),
      z ∈ cechCocycles (supportedModule F K) V p ∧
      a - finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p := by
  let S : Submodule R (CompactCechAmbient F p) :=
    { carrier := {a | ∃ (K : KSet X) (V : OpenCechCover X)
        (z : CechCochains (supportedModule F K) V p),
        z ∈ cechCocycles (supportedModule F K) V p ∧
        a - finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p}
      zero_mem' := ⟨⟨∅, isCompact_empty⟩, ⟨PUnit, fun _ => ⊤, fun _ => ⟨PUnit.unit, trivial⟩⟩, 0, zero_mem _, by
        rw [map_zero, sub_zero]
        exact zero_mem _⟩
      add_mem' := by
        rintro a b ⟨K, V, z, hz, ha⟩ ⟨L, W, w, hw, hb⟩
        obtain ⟨U, ⟨r⟩, ⟨s⟩⟩ := coverDirected X V W
        let M : KSet X := ⟨K.1 ∪ L.1, K.2.union L.2⟩
        have h1 : K ≤ M := show K.1 ⊆ K.1 ∪ L.1 from Set.subset_union_left
        have h2 : L ≤ M := show L.1 ⊆ K.1 ∪ L.1 from Set.subset_union_right
        refine ⟨M, U, cechMap (supportedMono F h1) r p z + cechMap (supportedMono F h2) s p w,
          add_mem (stage_cocycle_hom _ r p hz) (stage_cocycle_hom _ s p hw), ?_⟩
        have key := sub_mem (sub_mem (add_mem ha hb) (compact_push_rel F p h1 r hz))
          (compact_push_rel F p h2 s hw)
        refine (congrArg (· ∈ compactCechRel F p) ?_).mp key
        rw [map_add]
        abel
      smul_mem' := by
        rintro c a ⟨K, V, z, hz, ha⟩
        refine ⟨K, V, c • z, Submodule.smul_mem _ c hz, ?_⟩
        rw [map_smul, ← smul_sub]
        exact Submodule.smul_mem _ c ha }
  have le : compactCechZ F p ≤ S := by
    refine iSup_le fun KV => ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨KV.1, KV.2, z, hz, ?_⟩
    show finiteFiberCompactStageLof F p KV.1 KV.2 z -
      finiteFiberCompactStageLof F p KV.1 KV.2 z ∈ compactCechRel F p
    rw [sub_self]
    exact zero_mem _
  exact le ha

/-- The union of the supports occurring in a finite set of indices. -/
def compactStageSupport (T : Finset (KSet X × OpenCechCover X)) : KSet X :=
  ⟨⋃ KV ∈ T, KV.1.1, T.isCompact_biUnion fun KV _ => KV.1.2⟩

/-- The product of the covers occurring in a finite set of indices. -/
def compactStageCover (T : Finset (KSet X × OpenCechCover X)) : OpenCechCover X :=
  stageProdCover (T.image Prod.snd)

theorem compactStage_le {T : Finset (KSet X × OpenCechCover X)} {KV} (h : KV ∈ T) :
    KV.1 ≤ compactStageSupport T :=
  show KV.1.1 ⊆ ⋃ KV ∈ T, KV.1.1 from fun _ hx => Set.mem_iUnion₂.2 ⟨KV, h, hx⟩

/-- The projection of the product cover onto the cover of a member. -/
def compactStageRef (T : Finset (KSet X × OpenCechCover X)) {KV} (h : KV ∈ T) :
    CoverRefinement KV.2 (compactStageCover T) :=
  stageProdRef (T.image Prod.snd) (Finset.mem_image_of_mem _ h)

/-- Push all summands indexed by `T` to the common support and cover. -/
def compactStageMap (F : OpenModule R X) (p : ℕ) (T : Finset (KSet X × OpenCechCover X)) :
    CompactCechAmbient F p →ₗ[R]
      CechCochains (supportedModule F (compactStageSupport T)) (compactStageCover T) p :=
  DirectSum.toModule R (KSet X × OpenCechCover X)
    (CechCochains (supportedModule F (compactStageSupport T)) (compactStageCover T) p) fun KV =>
    if h : KV ∈ T then
      cechMap (supportedMono F (compactStage_le h)) (compactStageRef T h) p else 0

theorem compactStageMap_lof (F : OpenModule R X) (p : ℕ) (T : Finset (KSet X × OpenCechCover X))
    (K : KSet X) (V : OpenCechCover X) (h : (K, V) ∈ T)
    (z : CechCochains (supportedModule F K) V p) :
    compactStageMap F p T (finiteFiberCompactStageLof F p K V z) =
      cechMap (supportedMono F (compactStage_le h)) (compactStageRef T h) p z := by
  have e : compactStageMap F p T (finiteFiberCompactStageLof F p K V z) =
      (if h : (K, V) ∈ T then
        cechMap (supportedMono F (compactStage_le h)) (compactStageRef T h) p else 0) z :=
    DirectSum.toModule_lof (R := R)
      (M := fun KV : KSet X × OpenCechCover X => CechCochains (supportedModule F KV.1) KV.2 p)
      (N := CechCochains (supportedModule F (compactStageSupport T)) (compactStageCover T) p)
      (K, V) z
  rw [e, dif_pos h]

/-- Elements which become coboundaries at all large enough common stages. -/
def compactStageNull (F : OpenModule R X) (p : ℕ) : Submodule R (CompactCechAmbient F p) where
  carrier := {a | ∀ᶠ T in atTop, compactStageMap F p T a ∈
    cechCoboundaries (supportedModule F (compactStageSupport T)) (compactStageCover T) p}
  zero_mem' := Eventually.of_forall fun T => by
    rw [map_zero]
    exact zero_mem _
  add_mem' ha hb := by
    filter_upwards [ha, hb] with T h1 h2
    rw [map_add]
    exact add_mem h1 h2
  smul_mem' c a ha := by
    filter_upwards [ha] with T h
    rw [map_smul]
    exact Submodule.smul_mem _ c h

theorem compactStage_rel_le_null (F : OpenModule R X) (p : ℕ) :
    compactCechRel F p ≤ compactStageNull F p := by
  refine sup_le (iSup_le fun KV => ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨b, hb, rfl⟩
    show ∀ᶠ T in atTop, compactStageMap F p T (finiteFiberCompactStageLof F p KV.1 KV.2 b) ∈
      cechCoboundaries (supportedModule F (compactStageSupport T)) (compactStageCover T) p
    filter_upwards [eventually_ge_atTop ({KV} : Finset (KSet X × OpenCechCover X))] with T hT
    have h : (KV.1, KV.2) ∈ T := hT (Finset.mem_singleton_self KV)
    rw [compactStageMap_lof F p T _ _ h]
    exact stage_coboundary_hom _ _ p hb
  · rintro y (⟨K, V, W, f, z, hz, rfl⟩ | ⟨K, L, hKL, V, z, hz, rfl⟩)
    · show ∀ᶠ T in atTop, compactStageMap F p T
        (finiteFiberCompactStageLof F p K W (cechMap (𝟙 (supportedModule F K).diagram) f p z) -
          finiteFiberCompactStageLof F p K V z) ∈
        cechCoboundaries (supportedModule F (compactStageSupport T)) (compactStageCover T) p
      filter_upwards [eventually_ge_atTop
        ({(K, V), (K, W)} : Finset (KSet X × OpenCechCover X))] with T hT
      have hV : (K, V) ∈ T := hT (by simp)
      have hW : (K, W) ∈ T := hT (by simp)
      have hK : K ≤ compactStageSupport T := compactStage_le hV
      set L := compactStageSupport T with hL
      rw [map_sub, compactStageMap_lof F p T _ _ hW, compactStageMap_lof F p T _ _ hV]
      have hy := stage_cocycle_hom (supportedMono F hK) (CoverRefinement.refl V) p hz
      have e1 : cechMap (supportedMono F hK) (compactStageRef T hW) p
            (cechMap (𝟙 (supportedModule F K).diagram) f p z) =
          cechMap (𝟙 (supportedModule F L).diagram) (stageCompRef f (compactStageRef T hW)) p
            (cechMap (supportedMono F hK) (CoverRefinement.refl V) p z) :=
        (stage_cechMap_trans (𝟙 (supportedModule F K).diagram) (supportedMono F hK)
          (supportedMono F hK) (fun _ _ => rfl) f (compactStageRef T hW) p z).trans
          (stage_cechMap_trans (supportedMono F hK) (𝟙 (supportedModule F L).diagram)
            (supportedMono F hK) (fun _ _ => rfl) (CoverRefinement.refl V)
            (stageCompRef f (compactStageRef T hW)) p z).symm
      have e2 : cechMap (supportedMono F hK) (compactStageRef T hV) p z =
          cechMap (𝟙 (supportedModule F L).diagram) (compactStageRef T hV) p
            (cechMap (supportedMono F hK) (CoverRefinement.refl V) p z) :=
        (stage_cechMap_trans (supportedMono F hK) (𝟙 (supportedModule F L).diagram)
          (supportedMono F hK) (fun _ _ => rfl) (CoverRefinement.refl V)
          (compactStageRef T hV) p z).symm
      show cechMap (supportedMono F hK) (compactStageRef T hW) p
            (cechMap (𝟙 (supportedModule F K).diagram) f p z) -
          cechMap (supportedMono F hK) (compactStageRef T hV) p z ∈
        cechCoboundaries (supportedModule F L) (compactStageCover T) p
      rw [e1, e2]
      exact finiteFiber_refinement_independence (supportedModule F L) V (compactStageCover T)
        (stageCompRef f (compactStageRef T hW)) (compactStageRef T hV) p _ hy
    · show ∀ᶠ T in atTop, compactStageMap F p T
        (finiteFiberCompactStageLof F p L V
            (cechMap (supportedMono F hKL) (CoverRefinement.refl V) p z) -
          finiteFiberCompactStageLof F p K V z) ∈
        cechCoboundaries (supportedModule F (compactStageSupport T)) (compactStageCover T) p
      filter_upwards [eventually_ge_atTop
        ({(K, V), (L, V)} : Finset (KSet X × OpenCechCover X))] with T hT
      have hK : (K, V) ∈ T := hT (by simp)
      have hL : (L, V) ∈ T := hT (by simp)
      rw [map_sub, compactStageMap_lof F p T _ _ hL, compactStageMap_lof F p T _ _ hK]
      have e : cechMap (supportedMono F (compactStage_le hL)) (compactStageRef T hL) p
            (cechMap (supportedMono F hKL) (CoverRefinement.refl V) p z) =
          cechMap (supportedMono F (compactStage_le hK)) (compactStageRef T hK) p z :=
        stage_cechMap_trans (supportedMono F hKL) (supportedMono F (compactStage_le hL))
          (supportedMono F (compactStage_le hK)) (fun _ _ => rfl) (CoverRefinement.refl V)
          (compactStageRef T hL) p z
      rw [e, sub_self]
      exact zero_mem _

/-- A class vanishes iff it becomes a coboundary after enlarging the support and refining. -/
theorem finiteFiber_compact_stage_zero (F : OpenModule R X) (p : ℕ) (K : KSet X)
    (V : OpenCechCover X) (z : CechCochains (supportedModule F K) V p)
    (hz : z ∈ cechCocycles (supportedModule F K) V p) :
    finiteFiberCompactStageLof F p K V z ∈ compactCechRel F p ↔
      ∃ (L : KSet X) (h : K ≤ L) (W : OpenCechCover X) (r : CoverRefinement V W),
        cechMap (supportedMono F h) r p z ∈ cechCoboundaries (supportedModule F L) W p := by
  constructor
  · intro h
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (compactStage_rel_le_null F p h)
    have hV : (K, V) ∈ insert (K, V) T₀ := Finset.mem_insert_self _ _
    have := hT₀ (insert (K, V) T₀) (Finset.subset_insert _ _)
    rw [compactStageMap_lof F p _ _ _ hV] at this
    exact ⟨_, compactStage_le hV, _, compactStageRef _ hV, this⟩
  · rintro ⟨L, h, W, r, hr⟩
    have a : finiteFiberCompactStageLof F p L W (cechMap (supportedMono F h) r p z) ∈
        compactCechRel F p :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (L, W) (Submodule.mem_map_of_mem hr))
    have b := sub_mem a (compact_push_rel F p h r hz)
    rwa [sub_sub_cancel] at b

end ImplicitAtlas.Full.XP.SheafImages
end
