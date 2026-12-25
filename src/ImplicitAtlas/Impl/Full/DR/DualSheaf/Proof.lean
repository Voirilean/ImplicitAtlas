import ImplicitAtlas.Impl.Full.DR.DualSheaf.Closed

/-! Pardon A.9.11–12: local constancy of the dual, its stalks and closed restriction. -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.DR.DualSheaf
open ImplicitAtlas.Full.HA

variable {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  {F : HA.OnCompacts R X} (hF : finiteLocal F) (M : ModuleCat.{0} R)

/-! ### Local constancy -/

include hF in
theorem restrict_iso (x : X) :
    ∃ (U : Opens X) (_ : x ∈ U) (N : ModuleCat.{0} R),
      Nonempty ((restrictOpen (dualOpenM F M) U).diagram ≅
        (constantOpen (X := U) N).diagram) := by
  let L := localFrame hF x
  refine ⟨L.S, L.mem, ModuleCat.of R (Fin L.a.rank → M), ⟨?_⟩⟩
  have hsh : OpenSheafCondition (G F M) := dual_sheaf hF
  let σ : ∀ W : Opens L.S, (G F M).obj (img L.S W) ≃ₗ[R] (restrictOpen (G F M) L.S).obj W :=
    fun W => LinearEquiv.ofBijective
      (inverseOpenSection (openInclusion L.S) (G F M) W (img L.S W) subset_rfl).hom
      (inverseOpenSection_bijective hsh L.S W)
  let T : ∀ W : Opens L.S, (G F M).obj (img L.S W) ≃ₗ[R]
      (constantOpen (X := L.S) (ModuleCat.of R (Fin L.a.rank → M))).obj W := fun W =>
    ((trivEquiv hF L.a (img L.S W) (img_le L.S W) L.S.2).trans
      (lcImage (R := R) W.1 (Fin L.a.rank → M))).trans
      (cEquiv (ModuleCat.of R (Fin L.a.rank → M)) W).symm
  have key : ∀ (W : Opens L.S) (φ : (G F M).obj (img L.S W)) (y : L.S) (hy : y ∈ W),
      cval (ModuleCat.of R (Fin L.a.rank → M)) W y hy (T W φ) =
        fun i => fib hF φ y.1 ⟨y, hy, rfl⟩
          ((L.a.fiber y.1 y.2).symm (Pi.single i 1)) := by
    intro W φ y hy
    exact cval_ofLC _ _ _ y hy
  refine NatIso.ofComponents
    (fun W => ((σ W.unop).symm.trans (T W.unop)).toModuleIso) ?_
  intro W W' i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨a, rfl⟩ := (σ W.unop).surjective z
  have h : W'.unop ≤ W.unop := leOfHom i.unop
  have er : (restrictOpen (G F M) L.S).res W.unop W'.unop h (σ W.unop a) =
      σ W'.unop ((G F M).res (img L.S W.unop) (img L.S W'.unop) (img_mono L.S h) a) := by
    have e1 := ConcreteCategory.congr_hom (inverseOpenSection_res (openInclusion L.S)
      (G F M) h (img L.S W.unop) subset_rfl) a
    have e2 := ConcreteCategory.congr_hom (inverseOpenSection_representative
      (openInclusion L.S) (G F M) W'.unop (img_mono L.S h) subset_rfl) a
    exact e1.trans e2.symm
  change T W'.unop ((σ W'.unop).symm
      ((restrictOpen (G F M) L.S).res W.unop W'.unop h (σ W.unop a))) =
    (constantOpen (X := L.S) (ModuleCat.of R (Fin L.a.rank → M))).res W.unop W'.unop h
      (T W.unop ((σ W.unop).symm (σ W.unop a)))
  rw [er, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  apply c_ext
  intro y hy
  rw [cval_res, key, key]
  funext j
  exact LinearMap.congr_fun (fib_res hF (img_mono L.S h) a y.1 ⟨y, hy, rfl⟩) _

include hF in
theorem dual_locallyConstant : LocallyConstantModule (dualOpenM F M) :=
  ⟨dual_sheaf hF, restrict_iso hF M⟩

/-! ### Stalks -/

def fibL (x : X) (V : Opens X) (hx : x ∈ V) :
    (G F M).obj V →ₗ[R] (F.obj (pointK x) →ₗ[R] M) where
  toFun φ := fib hF φ x hx
  map_add' φ ψ := fib_add hF φ ψ x hx
  map_smul' r φ := fib_smul hF r φ x hx

def stalkCone (x : X) : Cocone (openAroundDiagram (G F M) (pointK x).1) where
  pt := ModuleCat.of R (F.obj (pointK x) →ₗ[R] M)
  ι :=
    { app := fun V => ModuleCat.ofHom (fibL hF M x V.unop.1 (V.unop.2 rfl))
      naturality := fun V W i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro φ
        exact fib_res hF (show W.unop.1 ≤ V.unop.1 from leOfHom i.unop) φ x (W.unop.2 rfl) }

def stalkMap (x : X) : aroundSections (G F M) (pointK x).1 ⟶
    ModuleCat.of R (F.obj (pointK x) →ₗ[R] M) :=
  colimit.desc _ (stalkCone hF M x)

theorem stalkMap_germ (x : X) (V : Opens X) (h : (pointK x).1 ⊆ V.1) (φ : (G F M).obj V) :
    stalkMap hF M x (germι (G F M) (pointK x).1 V h φ) = fib hF φ x (h rfl) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (stalkCone hF M x) (op ⟨V, h⟩)) φ

theorem stalkMap_bijective (x : X) : Function.Bijective (stalkMap hF M x) := by
  constructor
  · change Function.Injective (stalkMap hF M x).hom
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨V, h, φ, rfl⟩ := germ_exists _ _ z
    have h0 : fib hF φ x (h rfl) = 0 := (stalkMap_germ hF M x V h φ).symm.trans hz
    obtain ⟨S0, a, ψ, N, hNV, hNS, hxN, hv⟩ := fib_lc hF φ x (h rfl)
    have hψ : ψ = 0 := by
      apply LinearMap.ext
      intro c
      have e := LinearMap.congr_fun ((hv x hxN).symm.trans h0)
        ((a.fiber x (hNS hxN)).symm c)
      simpa using e
    have hres : (G F M).res V N hNV φ = 0 := by
      apply hom_ext_fib hF
      intro y hy
      rw [fib_res, hv y hy, hψ, fib_zero, LinearMap.zero_comp]
    have hxN' : (pointK x).1 ⊆ N.1 := Set.singleton_subset_iff.mpr hxN
    rw [← germι_res (G F M) _ hNV hxN' φ, hres, map_zero]
  · intro ψ
    let L := localFrame hF x
    let ψ' : (Fin L.a.rank → R) →ₗ[R] M := ψ ∘ₗ (L.a.fiber x L.mem).symm.toLinearMap
    let h : ∀ z, z ∈ L.S → F.obj (pointK z) →ₗ[R] M := fun z hz =>
      ψ' ∘ₗ (L.a.fiber z hz).toLinearMap
    have hh : LCfam F M L.S h := fun y hy =>
      ⟨L.S, L.a, ψ', L.S, le_rfl, le_rfl, hy, fun z hz => rfl⟩
    have hx : (pointK x).1 ⊆ L.S.1 := Set.singleton_subset_iff.mpr L.mem
    refine ⟨germι (G F M) (pointK x).1 L.S hx (realise h hh), ?_⟩
    rw [stalkMap_germ, fib_realise]
    apply LinearMap.ext
    intro c
    exact congrArg ψ ((L.a.fiber x L.mem).symm_apply_apply c)

include hF in
theorem stalk_statement (x : X) : ∃ e : HA.compactStalk (localDual F M) x ≃ₗ[R]
      (HA.compactStalk F x →ₗ[R] M),
    ∀ (U : Opens X) (h : (pointK x).1 ⊆ U.1)
      (φ : (dualOpenM F M).obj U) (s : (HA.alphaToOpen F).obj U),
      HA.aroundι (HA.constantOpen M) U (pointK x) h
        ((HA.toConstantOpen M).app (op U)
          (e (HA.aroundι (dualOpenM F M) U (pointK x) h φ)
            (HA.insideπ F U (pointK x) h s))) =
      HA.aroundι (HA.constantOpen M) U (pointK x) h
        (HA.evalHomSections (HA.alphaToOpen F) (HA.constantOpen M) U φ s) := by
  refine ⟨LinearEquiv.ofBijective (stalkMap hF M x).hom (stalkMap_bijective hF M x), ?_⟩
  intro U h φ s
  have hx : x ∈ U := h rfl
  apply const_germ_eq M x U h
  rw [cval_toConstant]
  have e1 : (LinearEquiv.ofBijective (stalkMap hF M x).hom (stalkMap_bijective hF M x))
      (HA.aroundι (dualOpenM F M) U (pointK x) h φ) = fib hF φ x hx :=
    stalkMap_germ hF M x U h φ
  refine (LinearMap.congr_fun e1 _).trans ?_
  exact (val_eq_fib hF φ U le_rfl s x hx).symm

include hF in
theorem stalk_full : LocallyConstantModule (dualOpenM F M) ∧
    ∀ x : X, ∃ e : HA.compactStalk (localDual F M) x ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M),
      ∀ (U : Opens X) (h : (pointK x).1 ⊆ U.1)
        (φ : (dualOpenM F M).obj U) (s : (HA.alphaToOpen F).obj U),
        HA.aroundι (HA.constantOpen M) U (pointK x) h
          ((HA.toConstantOpen M).app (op U)
            (e (HA.aroundι (dualOpenM F M) U (pointK x) h φ)
              (HA.insideπ F U (pointK x) h s))) =
        HA.aroundι (HA.constantOpen M) U (pointK x) h
          (HA.evalHomSections (HA.alphaToOpen F) (HA.constantOpen M) U φ s) :=
  ⟨dual_locallyConstant hF M, stalk_statement hF M⟩

/-- A.9.11–12: local constancy, stalks and closed restriction of the dual. -/
theorem proved (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (F : HA.OnCompacts R X) (M : ModuleCat.{0} R) :
    dualStalkStatement F M ∧ ∀ p : ClosedPair F, closedDualComparison p M := by
  refine ⟨fun hF => stalk_full hF.2 M, fun p => ?_⟩
  haveI : CompactSpace p.Y := isCompact_iff_compactSpace.mp p.closed.isCompact
  exact ⟨⟨sheaf_on p.coeff p.closed, finiteLocal_on p.coeff.2 p.Y⟩, comp_iso p.coeff.2 M p⟩

end ImplicitAtlas.Full.DR.DualSheaf
end
