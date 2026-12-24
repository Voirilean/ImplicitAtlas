import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCover
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberGluing
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberOrdinaryStages
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCompactStages
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.CechPullback
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.OrdinaryCochainPullback
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SupportedCochainPullback

/-!
# Pardon, Lemma A.4.8: proper maps with finite fibers

For a proper map `f : X → Y` with finite fibers and a sheaf `F` on `X`, the pullbacks
`Ȟ^p(Y; f_*F) → Ȟ^p(X; F)` and `Ȟ^p_c(Y; f_*F) → Ȟ^p_c(X; F)` are bijective.  Pulled back
covers split into finite disjoint partitions cofinally, and along such a partition alternating
cochains of a sheaf (and of its sections with compact support) correspond bijectively.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped Topology DirectSum

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA

section Descent

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- A cocycle on a finite disjoint partition comes from a cocycle on the original cover. -/
theorem finiteFiber_cocycle_descent (G : OpenModule R X) (hG : OpenSheafCondition G)
    {V W : OpenCechCover X} (r : CoverRefinement V W) (hr : IsFiniteCechPartition r) (p : ℕ)
    (z : CechCochains G W p) (hz : z ∈ cechCocycles G W p) :
    ∃ c ∈ cechCocycles G V p, cechMap (𝟙 G.diagram) r p c = z := by
  obtain ⟨c, hc, rfl⟩ := (finiteFiber_partition_alt G hG r hr p).2.2 z hz.1
  refine ⟨c, ⟨hc, LinearMap.mem_ker.2 ?_⟩, rfl⟩
  refine (finiteFiber_partition_alt G hG r hr (p+1)).2.1 _ _ ?_
  rw [← (finiteFiber_cechMap (F := G) (G := G) (𝟙 G.diagram) r p).2 c, map_zero]
  exact LinearMap.mem_ker.1 hz.2

/-- Being a coboundary can be tested after a finite disjoint partition. -/
theorem finiteFiber_coboundary_descent (G : OpenModule R X) (hG : OpenSheafCondition G)
    {V W : OpenCechCover X} (r : CoverRefinement V W) (hr : IsFiniteCechPartition r) (p : ℕ)
    (c : CechCochains G V p)
    (h : cechMap (𝟙 G.diagram) r p c ∈ cechCoboundaries G W p) :
    c ∈ cechCoboundaries G V p := by
  cases p with
  | zero =>
      have h0 : cechMap (𝟙 G.diagram) r 0 c = 0 := (Submodule.mem_bot R).1 h
      have : c = 0 := (finiteFiber_partition_alt G hG r hr 0).2.1 c 0 (by rw [h0, map_zero])
      rw [this]
      exact zero_mem _
  | succ q =>
      obtain ⟨e', he', h'⟩ := Submodule.mem_map.1 h
      obtain ⟨e, he, rfl⟩ := (finiteFiber_partition_alt G hG r hr q).2.2 e' he'
      refine Submodule.mem_map.2 ⟨e, he, ?_⟩
      refine (finiteFiber_partition_alt G hG r hr (q+1)).2.1 _ _ ?_
      rw [← (finiteFiber_cechMap (F := G) (G := G) (𝟙 G.diagram) r q).2 e]
      exact h'

/-- The coboundary property of a cocycle does not depend on the chosen refinement map. -/
theorem finiteFiber_coboundary_transfer (G : OpenModule R X) {V W : OpenCechCover X}
    (a b : CoverRefinement V W) (p : ℕ) (z : CechCochains G V p) (hz : z ∈ cechCocycles G V p)
    (h : cechMap (𝟙 G.diagram) a p z ∈ cechCoboundaries G W p) :
    cechMap (𝟙 G.diagram) b p z ∈ cechCoboundaries G W p := by
  have k := finiteFiber_refinement_independence G V W b a p z hz
  have := add_mem k h
  rwa [sub_add_cancel] at this

end Descent

private theorem inducesIso_of {R : Type} {P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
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

section Stages

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

private def topCover (Y : Type) [TopologicalSpace Y] : OpenCechCover Y :=
  ⟨PUnit, fun _ => ⊤, fun _ => ⟨PUnit.unit, trivial⟩⟩

private theorem pullbackCochain_self (f : C(X, Y)) (F : OpenModule R X) (V : OpenCechCover Y)
    (p : ℕ) (d : CechCochains (directOpen f F) V p) : pullbackCochain f F V p d = d := by
  funext t
  exact F.res_self_apply (U := cechPatch (V.comap f) t) le_rfl (d t)

private theorem coboundary_of_pullback (f : C(X, Y)) (F : OpenModule R X)
    (V : OpenCechCover Y) (p : ℕ) (z : CechCochains (directOpen f F) V p)
    (h : pullbackCochain f F V p z ∈ cechCoboundaries F (V.comap f) p) :
    z ∈ cechCoboundaries (directOpen f F) V p := by
  rw [pullbackCochain_self] at h
  cases p with
  | zero => exact h
  | succ q => exact h

variable [T2Space X] [T2Space Y]

private theorem compactPullbackCochain_self (f : C(X, Y))
    (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X) (K : KSet Y)
    (V : OpenCechCover Y) (p : ℕ) (d : CechCochains (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F K V p d = d := by
  funext t
  exact Subtype.ext (compactPullbackCochain_val f hf F K V p d t)

private theorem coboundary_of_compactPullback (f : C(X, Y))
    (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X) (K : KSet Y)
    (V : OpenCechCover Y) (p : ℕ) (z : CechCochains (supportedModule (directOpen f F) K) V p)
    (h : compactPullbackCochain f hf F K V p z ∈
      cechCoboundaries (supportedModule F (preK f hf K)) (V.comap f) p) :
    z ∈ cechCoboundaries (supportedModule (directOpen f F) K) V p := by
  rw [compactPullbackCochain_self] at h
  cases p with
  | zero => exact h
  | succ q => exact h

variable [LocallyCompactSpace X] [LocallyCompactSpace Y]

private theorem ordinary_iso (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) (hF : OpenSheafCondition F)
    (p : ℕ) :
    InducesIso (cechZ Set.univ (directOpen f F) p) (cechRel Set.univ (directOpen f F) p)
      (cechZ Set.univ F p) (cechRel Set.univ F p) (pullbackAmbient f F p) := by
  have h := cech_pullback f F hF p
  refine inducesIso_of _ h ?_ ?_
  · intro b hb hbrel
    obtain ⟨V₀, z₀, hz₀, hb0⟩ := finiteFiber_open_stage_rep (directOpen f F) p b hb
    have k1 : pullbackAmbient f F p (finiteFiberStageLof (directOpen f F) p V₀ z₀) ∈
        cechRel Set.univ F p := by
      have := sub_mem hbrel (h.2 _ hb0)
      rwa [map_sub, sub_sub_cancel] at this
    have k2 : finiteFiberStageLof F p (V₀.comap f) (pullbackCochain f F V₀ p z₀) ∈
        cechRel Set.univ F p :=
      (congrArg (· ∈ cechRel Set.univ F p) (pullbackAmbient_lof f F p V₀ z₀)).mp k1
    have hy₀ := pullbackCochain_cocycle f F V₀ p hz₀
    obtain ⟨U, s, hs⟩ := (finiteFiber_open_stage_zero F p (V₀.comap f) _ hy₀).1 k2
    obtain ⟨V, m, W, r, hr, ⟨t⟩⟩ := finiteFiber_partition_refinement f hf hfin V₀ U
    have hz := stage_cocycle (directOpen f F) m p hz₀
    have h1 := stage_coboundary F t p hs
    rw [stage_cechMap_comp] at h1
    have h2 := finiteFiber_coboundary_transfer F (stageCompRef s t)
      (stageCompRef (pullbackCoverRefinement f m) r) p _ hy₀ h1
    rw [← stage_cechMap_comp, ← pullbackCochain_refine] at h2
    have h3 := finiteFiber_coboundary_descent F hF r hr p _ h2
    have hzc := coboundary_of_pullback f F V p _ h3
    have hV : finiteFiberStageLof (directOpen f F) p V
        (cechMap (𝟙 (directOpen f F).diagram) m p z₀) ∈ cechRel Set.univ (directOpen f F) p :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem V
        (Submodule.mem_iSup_of_mem (Set.mem_univ V) (Submodule.mem_map_of_mem hzc)))
    have := add_mem (sub_mem hb0 (stage_refine_rel (directOpen f F) p m hz₀)) hV
    convert this using 1
    abel
  · intro a ha
    obtain ⟨U, z, hz, haz⟩ := finiteFiber_open_stage_rep F p a ha
    obtain ⟨V, _, W, r, hr, ⟨s⟩⟩ :=
      finiteFiber_partition_refinement f hf hfin (topCover Y) U
    obtain ⟨c, hc, hcz⟩ :=
      finiteFiber_cocycle_descent F hF r hr p _ (stage_cocycle F s p hz)
    let d : CechCochains (directOpen f F) V p := c
    have hd : d ∈ cechCocycles (directOpen f F) V p := hc
    refine ⟨finiteFiberStageLof (directOpen f F) p V d,
      Submodule.mem_iSup_of_mem V (Submodule.mem_iSup_of_mem (Set.mem_univ V)
        (Submodule.mem_map_of_mem hd)), ?_⟩
    have e : pullbackAmbient f F p (finiteFiberStageLof (directOpen f F) p V d) =
        finiteFiberStageLof F p (V.comap f) c :=
      (pullbackAmbient_lof f F p V d).trans
        (congrArg (finiteFiberStageLof F p (V.comap f)) (pullbackCochain_self f F V p d))
    have k1 := stage_refine_rel F p r hc
    rw [hcz] at k1
    have k := sub_mem (sub_mem (stage_refine_rel F p s hz) k1) haz
    rw [e]
    convert k using 1
    abel

private theorem compact_iso (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) (hF : OpenSheafCondition F)
    (p : ℕ) :
    InducesIso (compactCechZ (directOpen f F) p) (compactCechRel (directOpen f F) p)
      (compactCechZ F p) (compactCechRel F p) (compactPullbackAmbient f hf F p) := by
  have h := cech_compact_pullback f hf F hF p
  refine inducesIso_of _ h ?_ ?_
  · intro b hb hbrel
    obtain ⟨K₀, V₀, z₀, hz₀, hb0⟩ := finiteFiber_compact_stage_rep (directOpen f F) p b hb
    have k1 : compactPullbackAmbient f hf F p
        (finiteFiberCompactStageLof (directOpen f F) p K₀ V₀ z₀) ∈ compactCechRel F p := by
      have := sub_mem hbrel (h.2 _ hb0)
      rwa [map_sub, sub_sub_cancel] at this
    have k2 : finiteFiberCompactStageLof F p (preK f hf K₀) (V₀.comap f)
        (compactPullbackCochain f hf F K₀ V₀ p z₀) ∈ compactCechRel F p :=
      (congrArg (· ∈ compactCechRel F p)
        (compactPullbackAmbient_lof f hf F p K₀ V₀ z₀)).mp k1
    have hy₀ := compactPullbackCochain_cocycle f hf F K₀ V₀ p hz₀
    obtain ⟨L, hL, U, s, hs⟩ :=
      (finiteFiber_compact_stage_zero F p (preK f hf K₀) (V₀.comap f) _ hy₀).1 k2
    let L' : KSet Y := ⟨K₀.1 ∪ f '' L.1, K₀.2.union (L.2.image f.continuous)⟩
    have h₀ : K₀ ≤ L' := show K₀.1 ⊆ K₀.1 ∪ f '' L.1 from Set.subset_union_left
    have h₁ : L ≤ preK f hf L' :=
      show L.1 ⊆ f ⁻¹' (K₀.1 ∪ f '' L.1) from
        fun x hx => Or.inr (Set.mem_image_of_mem f hx)
    have h01 : preK f hf K₀ ≤ preK f hf L' :=
      show f ⁻¹' K₀.1 ⊆ f ⁻¹' L'.1 from Set.preimage_mono h₀
    obtain ⟨V, m, W, r, hr, ⟨t⟩⟩ := finiteFiber_partition_refinement f hf hfin V₀ U
    have hz := stage_cocycle_hom (supportedMono (directOpen f F) h₀) m p hz₀
    have hu := stage_cocycle_hom (supportedMono F h01) (CoverRefinement.refl (V₀.comap f)) p hy₀
    have h1 := stage_coboundary_hom (supportedMono F h₁) t p hs
    have e1 : cechMap (supportedMono F h₁) t p
          (cechMap (supportedMono F hL) s p (compactPullbackCochain f hf F K₀ V₀ p z₀)) =
        cechMap (𝟙 (supportedModule F (preK f hf L')).diagram) (stageCompRef s t) p
          (cechMap (supportedMono F h01) (CoverRefinement.refl (V₀.comap f)) p
            (compactPullbackCochain f hf F K₀ V₀ p z₀)) := by
      rw [stage_cechMap_trans (supportedMono F hL) (supportedMono F h₁) (supportedMono F h01)
          (fun _ _ => rfl) s t p,
        stage_cechMap_trans (supportedMono F h01) (𝟙 (supportedModule F (preK f hf L')).diagram)
          (supportedMono F h01) (fun _ _ => rfl) (CoverRefinement.refl (V₀.comap f))
          (stageCompRef s t) p]
      rfl
    rw [e1] at h1
    have h2 := finiteFiber_coboundary_transfer (supportedModule F (preK f hf L'))
      (stageCompRef s t) (stageCompRef (pullbackCoverRefinement f m) r) p _ hu h1
    have e2 : compactPullbackCochain f hf F L' V p
          (cechMap (supportedMono (directOpen f F) h₀) m p z₀) =
        cechMap (𝟙 (supportedModule F (preK f hf L')).diagram) (pullbackCoverRefinement f m) p
          (cechMap (supportedMono F h01) (CoverRefinement.refl (V₀.comap f)) p
            (compactPullbackCochain f hf F K₀ V₀ p z₀)) := by
      have a : cechMap (supportedMono (directOpen f F) h₀) m p z₀ =
          cechMap (𝟙 (supportedModule (directOpen f F) L').diagram) m p
            (cechMap (supportedMono (directOpen f F) h₀) (CoverRefinement.refl V₀) p z₀) :=
        (stage_cechMap_trans (supportedMono (directOpen f F) h₀)
          (𝟙 (supportedModule (directOpen f F) L').diagram)
          (supportedMono (directOpen f F) h₀) (fun _ _ => rfl) (CoverRefinement.refl V₀) m p z₀).symm
      rw [a, compactPullbackCochain_refine, compactPullbackCochain_support]
    rw [← stage_cechMap_comp, ← e2] at h2
    have h3 := finiteFiber_coboundary_descent (supportedModule F (preK f hf L'))
      (finiteFiber_supported_sheaf F hF _) r hr p _ h2
    have hzc := coboundary_of_compactPullback f hf F L' V p _ h3
    have hV : finiteFiberCompactStageLof (directOpen f F) p L' V
        (cechMap (supportedMono (directOpen f F) h₀) m p z₀) ∈
          compactCechRel (directOpen f F) p :=
      Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (L', V) (Submodule.mem_map_of_mem hzc))
    have := add_mem (sub_mem hb0 (compact_push_rel (directOpen f F) p h₀ m hz₀)) hV
    convert this using 1
    abel
  · intro a ha
    obtain ⟨K, U, z, hz, haz⟩ := finiteFiber_compact_stage_rep F p a ha
    let L : KSet Y := ⟨f '' K.1, K.2.image f.continuous⟩
    have hKL : K ≤ preK f hf L :=
      show K.1 ⊆ f ⁻¹' (f '' K.1) from Set.subset_preimage_image _ _
    obtain ⟨V, _, W, r, hr, ⟨s⟩⟩ :=
      finiteFiber_partition_refinement f hf hfin (topCover Y) U
    obtain ⟨c, hc, hcz⟩ := finiteFiber_cocycle_descent (supportedModule F (preK f hf L))
      (finiteFiber_supported_sheaf F hF _) r hr p _
      (stage_cocycle_hom (supportedMono F hKL) s p hz)
    let d : CechCochains (supportedModule (directOpen f F) L) V p := c
    have hd : d ∈ cechCocycles (supportedModule (directOpen f F) L) V p := hc
    refine ⟨finiteFiberCompactStageLof (directOpen f F) p L V d,
      Submodule.mem_iSup_of_mem (L, V) (Submodule.mem_map_of_mem hd), ?_⟩
    have e : compactPullbackAmbient f hf F p
          (finiteFiberCompactStageLof (directOpen f F) p L V d) =
        finiteFiberCompactStageLof F p (preK f hf L) (V.comap f) c :=
      (compactPullbackAmbient_lof f hf F p L V d).trans
        (congrArg (finiteFiberCompactStageLof F p (preK f hf L) (V.comap f))
          (compactPullbackCochain_self f hf F L V p d))
    have k1 := compact_refine_rel F p (preK f hf L) r hc
    rw [hcz] at k1
    have k := sub_mem (sub_mem (compact_push_rel F p hKL s hz) k1) haz
    rw [e]
    convert k using 1
    abel

end Stages

/-- Pardon, Lemma A.4.8: for a proper map with finite fibers, `f^*` is an isomorphism on
`Ȟ^•` and on `Ȟ^•_c`. -/
theorem cech_finite_fiber {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y] (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (F : OpenModule R X) : FiniteFiberStatement (f := f) (hf := hf) (F := F) :=
  fun hfin hF p => ⟨ordinary_iso f hf F hfin hF p, compact_iso f hf F hfin hF p⟩

end ImplicitAtlas.Full.XP.SheafImages
