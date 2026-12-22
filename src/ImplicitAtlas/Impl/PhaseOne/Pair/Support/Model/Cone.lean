import ImplicitAtlas.Specs.PhaseOne

/-!
# Functoriality of mapping cones of cochain complexes of rational vector spaces

A commutative square `φ₁ ≫ b = a ≫ φ₂` of cochain complexes induces a morphism of mapping cones
`coneMap φ₁ φ₂ a b comm`, characterised by its components on `inl` and `inr`.  We record
functoriality (identity, composition, congruence), that the induced map is an isomorphism when `a`
and `b` are, and that it is degreewise surjective when `a` and `b` are.
-/

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace ImplicitAtlas.PhaseOne.PairModel

variable {F₁ G₁ F₂ G₂ F₃ G₃ : CochainComplex (ModuleCat.{0} ℚ) ℤ}
  (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (φ₃ : F₃ ⟶ G₃)

/-- The morphism of mapping cones induced by a commutative square. -/
def coneMap (a : F₁ ⟶ F₂) (b : G₁ ⟶ G₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingCone φ₁ ⟶ mappingCone φ₂ :=
  mappingCone.desc φ₁ ((Cochain.ofHom a).comp (mappingCone.inl φ₂) (zero_add _))
    (b ≫ mappingCone.inr φ₂) (by
      rw [δ_ofHom_comp, mappingCone.δ_inl, ← Cochain.ofHom_comp, reassoc_of% comm])

variable (a : F₁ ⟶ F₂) (b : G₁ ⟶ G₂) (comm : φ₁ ≫ b = a ≫ φ₂)

@[reassoc (attr := simp)]
lemma inl_v_coneMap (p q : ℤ) (h : p + (-1) = q) :
    (mappingCone.inl φ₁).v p q h ≫ (coneMap φ₁ φ₂ a b comm).f q =
      a.f p ≫ (mappingCone.inl φ₂).v p q h := by
  unfold coneMap
  rw [mappingCone.inl_v_desc_f]
  simp [Cochain.zero_cochain_comp_v]

@[reassoc (attr := simp)]
lemma inr_f_coneMap (p : ℤ) :
    (mappingCone.inr φ₁).f p ≫ (coneMap φ₁ φ₂ a b comm).f p =
      b.f p ≫ (mappingCone.inr φ₂).f p := by
  unfold coneMap
  rw [mappingCone.inr_f_desc_f]
  simp

/-- Two morphisms out of a mapping cone agree when they agree on `inl` and `inr`. -/
lemma hom_ext_cone {K : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f g : mappingCone φ₁ ⟶ K)
    (h1 : ∀ (p q : ℤ) (h : p + (-1) = q),
      (mappingCone.inl φ₁).v p q h ≫ f.f q = (mappingCone.inl φ₁).v p q h ≫ g.f q)
    (h2 : ∀ p : ℤ, (mappingCone.inr φ₁).f p ≫ f.f p = (mappingCone.inr φ₁).f p ≫ g.f p) :
    f = g :=
  HomologicalComplex.hom_ext _ _ fun j =>
    mappingCone.ext_from φ₁ (j + 1) j rfl (h1 (j + 1) j (by omega)) (h2 j)

lemma coneMap_id : coneMap φ₁ φ₁ (𝟙 F₁) (𝟙 G₁) (by simp) = 𝟙 _ := by
  apply hom_ext_cone
  · intro p q h
    simp
  · intro p
    simp

lemma coneMap_comp (a' : F₂ ⟶ F₃) (b' : G₂ ⟶ G₃) (comm' : φ₂ ≫ b' = a' ≫ φ₃)
    (comm'' : φ₁ ≫ (b ≫ b') = (a ≫ a') ≫ φ₃) :
    coneMap φ₁ φ₃ (a ≫ a') (b ≫ b') comm'' =
      coneMap φ₁ φ₂ a b comm ≫ coneMap φ₂ φ₃ a' b' comm' := by
  apply hom_ext_cone
  · intro p q h
    simp
  · intro p
    simp

lemma coneMap_congr (a₁ : F₁ ⟶ F₂) (b₁ : G₁ ⟶ G₂) (comm₁ : φ₁ ≫ b₁ = a₁ ≫ φ₂)
    (ha : a = a₁) (hb : b = b₁) :
    coneMap φ₁ φ₂ a b comm = coneMap φ₁ φ₂ a₁ b₁ comm₁ := by
  subst ha hb
  rfl

/-- The map of cones induced by isomorphisms is an isomorphism. -/
lemma isIso_coneMap [IsIso a] [IsIso b] : IsIso (coneMap φ₁ φ₂ a b comm) := by
  have comm' : φ₂ ≫ inv b = inv a ≫ φ₁ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← comm, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨⟨coneMap φ₂ φ₁ (inv a) (inv b) comm', ?_, ?_⟩⟩
  · rw [← coneMap_comp φ₁ φ₂ φ₁ a b comm (inv a) (inv b) comm' (by simp)]
    rw [coneMap_congr φ₁ φ₁ (a ≫ inv a) (b ≫ inv b) _ (𝟙 F₁) (𝟙 G₁) (by simp) (by simp)
      (by simp)]
    exact coneMap_id φ₁
  · rw [← coneMap_comp φ₂ φ₁ φ₂ (inv a) (inv b) comm' a b comm (by simp)]
    rw [coneMap_congr φ₂ φ₂ (inv a ≫ a) (inv b ≫ b) _ (𝟙 F₂) (𝟙 G₂) (by simp) (by simp)
      (by simp)]
    exact coneMap_id φ₂

/-- The map of cones is degreewise epi when `a` and `b` are. -/
lemma epi_coneMap_f (q : ℤ) [Epi (a.f (q + 1))] [Epi (b.f q)] :
    Epi ((coneMap φ₁ φ₂ a b comm).f q) := by
  refine ⟨fun {Z} f g h => ?_⟩
  apply mappingCone.ext_from φ₂ (q + 1) q rfl
  · have h1 := congrArg (fun t => (mappingCone.inl φ₁).v (q + 1) q (by omega) ≫ t) h
    simp only [inl_v_coneMap_assoc] at h1
    exact (cancel_epi (a.f (q + 1))).1 h1
  · have h1 := congrArg (fun t => (mappingCone.inr φ₁).f q ≫ t) h
    simp only [inr_f_coneMap_assoc] at h1
    exact (cancel_epi (b.f q)).1 h1

lemma surjective_coneMap_f (ha : ∀ i, Function.Surjective (a.f i))
    (hb : ∀ i, Function.Surjective (b.f i)) (q : ℤ) :
    Function.Surjective ((coneMap φ₁ φ₂ a b comm).f q) := by
  have e1 : Epi (a.f (q + 1)) := (ModuleCat.epi_iff_surjective _).2 (ha _)
  have e2 : Epi (b.f q) := (ModuleCat.epi_iff_surjective _).2 (hb _)
  haveI := epi_coneMap_f φ₁ φ₂ a b comm q
  exact (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- An element of a mapping cone with vanishing `fst` and `snd` components is zero. -/
lemma cone_eq_zero_of (q : ℤ) (w : (mappingCone φ₁).X q)
    (h1 : (mappingCone.fst φ₁).1.v q (q + 1) rfl w = 0)
    (h2 : (mappingCone.snd φ₁).v q q (add_zero q) w = 0) : w = 0 := by
  have hid : ((mappingCone.fst φ₁).1.v q (q + 1) rfl ≫ (mappingCone.inl φ₁).v (q + 1) q (by omega)
      + (mappingCone.snd φ₁).v q q (add_zero q) ≫ (mappingCone.inr φ₁).f q) w =
      (𝟙 ((mappingCone φ₁).X q)) w :=
    ConcreteCategory.congr_hom (mappingCone.id_X φ₁ q (q + 1) rfl) w
  have e : ((mappingCone.fst φ₁).1.v q (q + 1) rfl ≫ (mappingCone.inl φ₁).v (q + 1) q (by omega)
      + (mappingCone.snd φ₁).v q q (add_zero q) ≫ (mappingCone.inr φ₁).f q) w =
      (mappingCone.inl φ₁).v (q + 1) q (by omega) ((mappingCone.fst φ₁).1.v q (q + 1) rfl w)
      + (mappingCone.inr φ₁).f q ((mappingCone.snd φ₁).v q q (add_zero q) w) := rfl
  rw [e, h1, h2, map_zero, map_zero, add_zero] at hid
  exact hid.symm

end ImplicitAtlas.PhaseOne.PairModel
end
