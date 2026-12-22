import ImplicitAtlas.Specs.Full.SA.RigidCech

/-! The universal characterization of the A.4 groups forces the comparison;
A.9.4(ii) on cohomology and compatibility with rational coefficients. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA.RigidCech
variable {R : Type} [CommRing R] {X Y : Type}

section Uniqueness
variable {A : Type} [Preorder A] {s : A → Set X} {P : FinCover s → Prop}
  {G : Sections R A} {q : ℤ} {M N : ModuleCat.{0} R}
  {a : Leg G s q M} {b : Leg G s q N}

theorem IsDirectLimit.separates (ha : IsDirectLimit G P q a)
    (u : M ⟶ M) (hu : ∀ U, P U → a U ≫ u = a U) : u = 𝟙 M :=
  (ha.2.2 M a ha.2.1).unique hu (fun _ _ => Category.comp_id _)

/-- Two realizations on the same finite covers have a unique comparison
intertwining the structure maps. No isomorphism is supplied as data. -/
theorem IsDirectLimit.uniqueIso (ha : IsDirectLimit G P q a)
    (hb : IsDirectLimit G P q b) :
    ∃! e : M ≅ N, ∀ U, P U → a U ≫ e.hom = b U := by
  obtain ⟨f, hf, uniq⟩ := ha.2.2 N b hb.2.1
  obtain ⟨g, hg, _⟩ := hb.2.2 M a ha.2.1
  have hfg : f ≫ g = 𝟙 M := ha.separates _ fun U h => by
    rw [← Category.assoc, hf U h, hg U h]
  have hgf : g ≫ f = 𝟙 N := hb.separates _ fun U h => by
    rw [← Category.assoc, hg U h, hf U h]
  refine ⟨⟨f,g,hfg,hgf⟩,hf,?_⟩
  intro e he
  exact Iso.ext (uniq e.hom he)

end Uniqueness

variable [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]

theorem rational_complex (F : KPresheaf X) :
    kCech (HA.ofKPresheaf F) = ImplicitAtlas.Full.SA.kCech F := rfl

theorem rational_pull [T2Space Y] (f : C(X,Y)) (F : KPresheaf X) :
    kCechPull f (HA.ofKPresheaf F) = ImplicitAtlas.Full.SA.kCechPull f F := rfl

omit [CompactSpace Y] in
theorem push_eq_directK [T2Space Y] (f : C(X,Y)) (F : HA.KComplex R X) :
    kPush f F = HA.directK f
      (fun L => (L.2.isClosed.preimage f.continuous).isCompact) F := rfl

omit [CompactSpace X] [CompactSpace Y] in
theorem push_eq_directOpen (f : C(X,Y)) (F : HA.OpenModule R X) :
    pushforward f F.diagram = (HA.directOpen f F).diagram := rfl

omit [CompactSpace X] [CompactSpace Y] in
theorem compactPull_on_cohomology [T2Space X] [T2Space Y] (f : C(X,Y))
    (hf : IsProperMap f) (F : OpenPresheaf R X) (K : KSet Y) (q : ℤ) :
    HomologicalComplex.homologyMap (compactSupportCechIn (pushforward f F) K) q ≫
      HomologicalComplex.homologyMap (compactSupportPull f hf F) q =
    HomologicalComplex.homologyMap (supportPull f hf F K) q ≫
      HomologicalComplex.homologyMap (compactSupportCechIn F (supportInverse f hf K)) q := by
  rw [← HomologicalComplex.homologyMap_comp, compactSupportPull_ι,
    HomologicalComplex.homologyMap_comp]

end ImplicitAtlas.Full.SA.RigidCech
end
