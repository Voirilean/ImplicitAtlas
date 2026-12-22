import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

/-!
# Elementary facts about the open Čech data (HA03)

Checks of the definitions of `Specs/Full/HA/OpenCechSupports.lean` against Pardon A.4.1–3 that
need no analysis: the remarks A.4.1–2 about covers, and the behaviour of the support operations.
-/

open CategoryTheory TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- Remark A.4.1: any two covers have a common refinement, so the covers are directed. -/
theorem coverDirected (X : Type) [TopologicalSpace X] : CoverDirectedStatement X := by
  intro V W
  refine ⟨⟨V.ι × W.ι, fun ab => V.set ab.1 ⊓ W.set ab.2, fun x => ?_⟩,
    ⟨⟨Prod.fst, fun _ => inf_le_left⟩⟩, ⟨⟨Prod.snd, fun _ => inf_le_right⟩⟩⟩
  obtain ⟨a, ha⟩ := V.covers x
  obtain ⟨b, hb⟩ := W.covers x
  exact ⟨(a, b), ha, hb⟩

/-- Remark A.4.2: the empty cover of the empty space is a final object. -/
theorem emptyCover_final (X : Type) [TopologicalSpace X] [IsEmpty X] :
    EmptyCoverFinalStatement X := by
  intro V
  refine ⟨⟨⟨fun e => Empty.elim e, fun e => Empty.elim e⟩⟩, ⟨fun f g => ?_⟩⟩
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  have : f = g := funext fun e => Empty.elim e
  subst this
  rfl

/-- The intersection over the empty tuple is the whole space. -/
theorem cechPatch_nil (V : OpenCechCover X) (t : Fin 0 → V.ι) : cechPatch V t = ⊤ :=
  Opens.ext (Set.eq_univ_of_forall fun _ i => i.elim0)

/-- The identity refinement with the identity coefficient map is the identity on cochains. -/
theorem cechMap_id_refl (F : OpenModule R X) (V : OpenCechCover X) (p : ℕ)
    (c : CechCochains F V p) : cechMap (𝟙 F.diagram) (CoverRefinement.refl V) p c = c := by
  funext t
  exact F.res_self_apply _ (c t)

section Supports
variable [T2Space X]

theorem removeCompact_empty (U : Opens X) : removeCompact U ⟨∅, isCompact_empty⟩ = U :=
  Opens.ext (Set.diff_empty)

/-- Sections supported in a compact set missing `U` vanish. -/
theorem supportedSections_eq_bot_of_disjoint (F : OpenModule R X) (U : Opens X) (K : KSet X)
    (h : Disjoint (U : Set X) K.1) : supportedSections F U K = ⊥ := by
  have hle : U ≤ removeCompact U K :=
    fun _ hx => ⟨hx, fun hxK => Set.disjoint_left.mp h hx hxK⟩
  rw [eq_bot_iff]
  intro x hx
  have hx' : F.res U (removeCompact U K) (removeCompact_le U K) x = 0 := hx
  have h1 := F.res_res_apply (removeCompact_le U K) hle x
  have h0 : F.res (removeCompact U K) U hle 0 = 0 := map_zero (F.res _ _ _).hom
  rw [hx', h0, F.res_self_apply] at h1
  exact (Submodule.mem_bot R).mpr h1.symm

/-- Supports in the empty set: no nonzero sections. -/
theorem supportedSections_empty (F : OpenModule R X) (U : Opens X) :
    supportedSections F U ⟨∅, isCompact_empty⟩ = ⊥ :=
  supportedSections_eq_bot_of_disjoint F U _ (Set.disjoint_empty _)

open Classical in
/-- On a summand, the map `Ȟ_c → Ȟ` of A.4.5 is the coefficient inclusion of the cochains. -/
theorem compactToOpenAmbient_lof (F : OpenModule R X) (p : ℕ) (K : KSet X) (V : OpenCechCover X)
    (c : CechCochains (supportedModule F K) V p) :
    compactToOpenAmbient F p
        (DirectSum.lof R (KSet X × OpenCechCover X)
          (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (K, V) c) =
      DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) V
        (cechMap (supportedInclusion F K) (CoverRefinement.refl V) p c) := by
  unfold compactToOpenAmbient
  exact DirectSum.toModule_lof (R := R)
    (M := fun KV : KSet X × OpenCechCover X => CechCochains (supportedModule F KV.1) KV.2 p)
    (N := CechAmbient F p) (K, V) c

end Supports

end ImplicitAtlas.Full.HA
end
