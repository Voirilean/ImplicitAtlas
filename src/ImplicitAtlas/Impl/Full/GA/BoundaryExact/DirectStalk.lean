import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction

/-! Pardon (4.4.2) and (A.6.3): stalks of the direct image on the boundary.
We use A.1.2 and A.3.1 directly. A relative open has a largest ambient
extension, obtained by removing its closed complement in the boundary. -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact
open HA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
  {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
  (A : Atlas X ι d)

private abbrev traceOpen (U : Opens X) : Opens ↥A.boundary :=
  Opens.comap (boundaryInclusion A) U

private def ambient (V : Opens ↥A.boundary) : Opens X :=
  ⟨(Subtype.val '' V.1ᶜ)ᶜ,
    (A.boundary_closed.isClosedMap_subtype_val _ V.2.isClosed_compl).isOpen_compl⟩

private theorem ambient_mono {V W : Opens ↥A.boundary} (h : V ≤ W) :
    ambient A V ≤ ambient A W :=
  Set.compl_subset_compl.mpr (Set.image_mono (Set.compl_subset_compl.mpr h))

private theorem trace_le (V : Opens ↥A.boundary) : traceOpen A (ambient A V) ≤ V := by
  intro x hx
  by_contra hn
  exact hx ⟨x, hn, rfl⟩

private theorem le_ambient (U : Opens X) : U ≤ ambient A (traceOpen A U) := by
  intro x hx
  rintro ⟨y, hy, rfl⟩
  exact hy hx

private theorem mem_ambient {V : Opens ↥A.boundary} {x : ↥A.boundary} (hx : x ∈ V) :
    x.val ∈ ambient A V := by
  rintro ⟨y, hy, h⟩
  exact hy ((Subtype.ext h : y = x).symm ▸ hx)

private theorem restrict_germ {Y : Type} [TopologicalSpace Y] (F : OpenModule R Y)
    {U V : Opens Y} (h : V ≤ U) (y : Y) (hy : y ∈ V) :
    F.res U V h ≫ openGerm F V y hy = openGerm F U y (h hy) := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (openGerm_res F h y hy)

variable (F : OpenModule R ↥A.boundary) (x : ↥A.boundary)
local notation "G" => directOpen (boundaryInclusion A) F

/-- The section over U is already a section on its trace. -/
private def forwardCocone : Cocone (openAroundDiagram G {x.val}) where
  pt := openStalk F x
  ι :=
    { app := fun j => openGerm F (traceOpen A j.unop.1) x
        (show x.val ∈ j.unop.1 from Set.singleton_subset_iff.mp j.unop.2)
      naturality := by
        intro j k i
        have h : k.unop.1 ≤ j.unop.1 := leOfHom i.unop
        have hx : x.val ∈ k.unop.1 := Set.singleton_subset_iff.mp k.unop.2
        exact (restrict_germ F (OrderHomClass.mono (Opens.comap (boundaryInclusion A)) h) x hx).trans
          (Category.comp_id _).symm }

private def forward : openStalk G x.val ⟶ openStalk F x :=
  colimit.desc _ (forwardCocone A F x)

private theorem germ_forward (U : Opens X) (hx : x.val ∈ U) :
    openGerm G U x.val hx ≫ forward A F x = openGerm F (traceOpen A U) x hx :=
  colimit.ι_desc (forwardCocone A F x) (op ⟨U,Set.singleton_subset_iff.mpr hx⟩)

/-- The restriction avoids transporting section types along equalities of opens. -/
private def liftGerm (V : Opens ↥A.boundary) (hx : x ∈ V) :
    F.obj V ⟶ openStalk G x.val :=
  F.res V _ (trace_le A V) ≫ openGerm G (ambient A V) x.val (mem_ambient A hx)

private theorem res_liftGerm {V W : Opens ↥A.boundary} (h : W ≤ V) (hx : x ∈ W) :
    F.res V W h ≫ liftGerm A F x W hx = liftGerm A F x V (h hx) := by
  unfold liftGerm
  rw [← Category.assoc, F.res_comp]
  have k := ambient_mono A h
  have hk : traceOpen A (ambient A W) ≤ traceOpen A (ambient A V) :=
    OrderHomClass.mono (Opens.comap (boundaryInclusion A)) k
  rw [← F.res_comp _ _ _ (trace_le A V) hk, Category.assoc]
  exact congrArg (fun u => F.res V _ (trace_le A V) ≫ u)
    (restrict_germ G k x.val (mem_ambient A hx))

private def backCocone : Cocone (openAroundDiagram F {x}) where
  pt := openStalk G x.val
  ι :=
    { app := fun j => liftGerm A F x j.unop.1 (Set.singleton_subset_iff.mp j.unop.2)
      naturality := by
        intro j k i
        have h : k.unop.1 ≤ j.unop.1 := leOfHom i.unop
        exact (res_liftGerm A F x h (Set.singleton_subset_iff.mp k.unop.2)).trans
          (Category.comp_id _).symm }

private def back : openStalk F x ⟶ openStalk G x.val :=
  colimit.desc _ (backCocone A F x)

private theorem germ_back (V : Opens ↥A.boundary) (hx : x ∈ V) :
    openGerm F V x hx ≫ back A F x = liftGerm A F x V hx :=
  colimit.ι_desc (backCocone A F x) (op ⟨V,Set.singleton_subset_iff.mpr hx⟩)

private theorem back_forward : back A F x ≫ forward A F x = 𝟙 (openStalk F x) := by
  apply colimit.hom_ext
  intro j
  have hx : x ∈ j.unop.1 := Set.singleton_subset_iff.mp j.unop.2
  change openGerm F j.unop.1 x hx ≫ _ = openGerm F j.unop.1 x hx ≫ _
  rw [Category.comp_id, ← Category.assoc, germ_back, liftGerm, Category.assoc,
    germ_forward, restrict_germ]

private theorem forward_back : forward A F x ≫ back A F x = 𝟙 (openStalk G x.val) := by
  apply colimit.hom_ext
  intro j
  let U := j.unop.1
  have hx : x.val ∈ U := Set.singleton_subset_iff.mp j.unop.2
  change openGerm G U x.val hx ≫ _ = openGerm G U x.val hx ≫ _
  rw [Category.comp_id, ← Category.assoc, germ_forward, germ_back, liftGerm]
  have h := le_ambient A U
  have ht : traceOpen A U ≤ traceOpen A (ambient A (traceOpen A U)) :=
    OrderHomClass.mono (Opens.comap (boundaryInclusion A)) h
  have hg := restrict_germ G h x.val hx
  change F.res _ _ ht ≫ openGerm G U x.val hx = _ at hg
  rw [← hg, ← Category.assoc, F.res_comp, F.res_id, Category.id_comp]

private def stalkEquiv : openStalk G x.val ≃ₗ[R] openStalk F x where
  toLinearMap := (forward A F x).hom
  invFun := back A F x
  left_inv := fun a => ConcreteCategory.congr_hom (forward_back A F x) a
  right_inv := fun a => ConcreteCategory.congr_hom (back_forward A F x) a

/-- Stalk identification on the right of (4.4.2), including its germ formula. -/
theorem directStalk (Obd : OrientationSystem ↥A.boundary R) :
    ∃ σ : ∀ y : ↥A.boundary,
        openStalk (directOpen (boundaryInclusion A) Obd.openModule) y.val ≃ₗ[R]
          Obd.fiber y,
      BoundaryStalkId A Obd σ := by
  refine ⟨stalkEquiv A Obd.openModule, ?_⟩
  intro y U hy s
  exact ConcreteCategory.congr_hom (germ_forward A Obd.openModule y U hy) s

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
