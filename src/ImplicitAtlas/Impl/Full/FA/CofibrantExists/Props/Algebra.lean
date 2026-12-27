import ImplicitAtlas.Specs.Full.FA.MappingCylinderTerm
import ImplicitAtlas.Specs.Full.FA.TensorFamily

/-!
The algebra behind Pardon, Lemmas 7.4.3-7.4.4: the lifting property of latching maps, its
propagation to downward closed sets, to tensor products (pushout-product) and to the mapping
cylinder.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.CofibrantExists

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ImplicitAtlas.Full.FA
open scoped TensorProduct

variable {R : Type} [CommRing R] {I : Type} [PartialOrder I]

/-- The relative lifting property of the latching map of `F` at `x`. -/
def Latch (F : I ⥤ ModuleCat.{0} R) (x : I) : Prop :=
  ∀ (M N : ModuleCat.{0} R) (p : M ⟶ N), Function.Surjective p.hom →
    ∀ (g : ∀ y, F.obj y ⟶ M) (f : F.obj x ⟶ N),
      (∀ y z (h : y ≤ z), z < x → F.map (homOfLE h) ≫ g z = g y) →
      (∀ y (h : y < x), g y ≫ p = F.map (homOfLE h.le) ≫ f) →
      ∃ k : F.obj x ⟶ M, (∀ y (h : y < x), F.map (homOfLE h.le) ≫ k = g y) ∧ k ≫ p = f

theorem map_le (F : I ⥤ ModuleCat.{0} R) {a b c : I} (h : a ≤ b) (h' : b ≤ c) :
    F.map (homOfLE h) ≫ F.map (homOfLE h') = F.map (homOfLE (h.trans h')) := by
  rw [← F.map_comp]
  rfl

theorem map_refl (F : I ⥤ ModuleCat.{0} R) (a : I) (h : a ≤ a) : F.map (homOfLE h) = 𝟙 _ := by
  rw [show homOfLE h = 𝟙 a from Subsingleton.elim _ _, F.map_id]

/-- Extension of compatible lifts from one downward closed set to a larger one. -/
theorem extend [Finite I] (F : I ⥤ ModuleCat.{0} R) (T₀ : Set I) (h₀ : IsLowerSet T₀)
    (T₁ : Set I) (h₁ : IsLowerSet T₁) (h₀₁ : T₀ ⊆ T₁)
    (hL : ∀ x ∈ T₁, x ∉ T₀ → Latch F x)
    {M N : ModuleCat.{0} R} (p : M ⟶ N) (hp : Function.Surjective p.hom)
    (g : ∀ y, F.obj y ⟶ M) (f : ∀ y, F.obj y ⟶ N)
    (hg : ∀ y z (h : y ≤ z), z ∈ T₀ → F.map (homOfLE h) ≫ g z = g y)
    (hf : ∀ y z (h : y ≤ z), z ∈ T₁ → F.map (homOfLE h) ≫ f z = f y)
    (hgf : ∀ y ∈ T₀, g y ≫ p = f y) :
    ∃ g' : ∀ y, F.obj y ⟶ M, (∀ y z (h : y ≤ z), z ∈ T₁ → F.map (homOfLE h) ≫ g' z = g' y) ∧
      (∀ y ∈ T₀, g' y = g y) ∧ (∀ y ∈ T₁, g' y ≫ p = f y) := by
  generalize hn : (T₁ \ T₀).ncard = n
  induction n using Nat.strong_induction_on generalizing T₁ with
  | h n ih =>
    by_cases he : T₁ ⊆ T₀
    · exact ⟨g, fun y z h hz => hg y z h (he hz), fun _ _ => rfl, fun y hy => hgf y (he hy)⟩
    have hne : (T₁ \ T₀).Nonempty := by rwa [Set.diff_nonempty]
    obtain ⟨m, hm, hmax⟩ := Set.Finite.exists_maximal_wrt id (T₁ \ T₀) (Set.toFinite _) hne
    have hmax' : ∀ z ∈ T₁, m ≤ z → z = m := fun z hz hmz => by
      by_cases hz0 : z ∈ T₀
      · exact absurd (h₀ hmz hz0) hm.2
      · exact (hmax z ⟨hz, hz0⟩ hmz).symm
    have h1' : IsLowerSet (T₁ \ {m}) := fun a b hab ha => ⟨h₁ hab ha.1, fun hb => by
      have hbm : b = m := hb
      subst hbm
      exact ha.2 (hmax' a ha.1 hab)⟩
    have h01' : T₀ ⊆ T₁ \ {m} := fun a ha => ⟨h₀₁ ha, fun e => by
      have ham : a = m := e
      exact hm.2 (ham ▸ ha)⟩
    have hlt : ((T₁ \ {m}) \ T₀).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
      constructor
      · exact fun a ha => ⟨ha.1.1, ha.2⟩
      · exact fun h => (h hm).1.2 rfl
    obtain ⟨g', c', e', q'⟩ := ih _ hlt (T₁ \ {m}) h1' h01' (fun x hx => hL x hx.1)
      (fun y z h hz => hf y z h hz.1) rfl
    have hlow : ∀ y, y < m → y ∈ T₁ \ {m} := fun y hy => ⟨h₁ hy.le hm.1, ne_of_lt hy⟩
    obtain ⟨k, k1, k2⟩ := hL m hm.1 hm.2 M N p hp g' (f m)
      (fun y z h hz => c' y z h (hlow z hz))
      (fun y hy => by rw [q' y (hlow y hy), hf y m hy.le hm.1])
    classical
    have hu : ∀ y, y ≠ m → Function.update g' m k y = g' y := fun y hy => by
      simp only [Function.update, dif_neg hy]
    have hum : Function.update g' m k m = k := by
      simp only [Function.update, dif_pos]
    refine ⟨Function.update g' m k, ?_, ?_, ?_⟩
    · intro y z h hz
      by_cases hzm : z = m
      · subst z
        by_cases hym : y = m
        · subst y
          rw [map_refl, Category.id_comp]
        · rw [hum, hu y hym]
          exact k1 y (lt_of_le_of_ne h hym)
      · have hym : y ≠ m := fun e => hzm (hmax' z hz (e ▸ h))
        rw [hu z hzm, hu y hym]
        exact c' y z h ⟨hz, hzm⟩
    · intro y hy
      have hym : y ≠ m := fun e => hm.2 (e ▸ hy)
      rw [hu y hym]
      exact e' y hy
    · intro y hy
      by_cases hym : y = m
      · subst y
        rw [hum]
        exact k2
      · rw [hu y hym]
        exact q' y ⟨hy, hym⟩

/-- The structure maps are split once the lifting property holds. -/
theorem split_of_latch [Finite I] (F : I ⥤ ModuleCat.{0} R) (v w : I) (h : w ≤ v)
    (hL : ∀ y ≤ v, ¬ y ≤ w → Latch F y) :
    ∃ r : F.obj v ⟶ F.obj w, F.map (homOfLE h) ≫ r = 𝟙 _ := by
  classical
  let g : ∀ y, F.obj y ⟶ F.obj w := fun y => if hy : y ≤ w then F.map (homOfLE hy) else 0
  have hg : ∀ y z (h : y ≤ z), z ∈ Set.Iic w → F.map (homOfLE h) ≫ g z = g y := by
    intro y z hyz hz
    have hz' : z ≤ w := hz
    have hy' : y ≤ w := hyz.trans hz'
    simp only [g, dif_pos hz', dif_pos hy']
    exact map_le F hyz hz'
  obtain ⟨g', c', e', _⟩ := extend F (Set.Iic w) (isLowerSet_Iic w) (Set.Iic v)
    (isLowerSet_Iic v) (Set.Iic_subset_Iic.mpr h) (fun x hx hx' => hL x hx hx')
    (M := F.obj w) (N := ModuleCat.of R PUnit) 0 (fun x => ⟨0, Subsingleton.elim _ _⟩) g
    (fun _ => 0) hg (fun _ _ _ _ => comp_zero) (fun _ _ => comp_zero)
  refine ⟨g' v, ?_⟩
  rw [c' w v h (show v ≤ v from le_rfl), e' w (show w ≤ w from le_rfl)]
  simp only [g, dif_pos (le_refl w)]
  exact map_refl F w _

/-- A colimit over a downward closed set with the lifting property is projective. -/
theorem projective_of_latch [Finite I] (F : I ⥤ ModuleCat.{0} R) (T : Set I) (hT : IsLowerSet T)
    (hL : ∀ y ∈ T, Latch F y) (A : ModuleCat.{0} R) (ι : ∀ y, F.obj y ⟶ A)
    (hι : ∀ y z (h : y ≤ z), z ∈ T → F.map (homOfLE h) ≫ ι z = ι y)
    (desc : ∀ (M : ModuleCat.{0} R) (g : ∀ y, F.obj y ⟶ M),
      (∀ y z (h : y ≤ z), z ∈ T → F.map (homOfLE h) ≫ g z = g y) →
      ∃ k : A ⟶ M, ∀ y ∈ T, ι y ≫ k = g y)
    (epi : ∀ (M : ModuleCat.{0} R) (a b : A ⟶ M), (∀ y ∈ T, ι y ≫ a = ι y ≫ b) → a = b) :
    Module.Projective R A := by
  refine Module.Projective.of_lifting_property ?_
  intro M N _ _ _ _ q φ hq
  obtain ⟨g', c', _, q'⟩ := extend F ∅ isLowerSet_empty T hT (Set.empty_subset _)
    (fun x hx _ => hL x hx) (M := ModuleCat.of R M) (N := ModuleCat.of R N) (ModuleCat.ofHom q) hq
    (fun _ => 0) (fun y => ι y ≫ ModuleCat.ofHom φ) (fun _ _ _ h => h.elim)
    (fun y z h hz => by rw [← Category.assoc, hι y z h hz]) (fun _ h => h.elim)
  obtain ⟨k, hk⟩ := desc _ g' c'
  refine ⟨k.hom, ?_⟩
  have h : k ≫ ModuleCat.ofHom q = ModuleCat.ofHom φ :=
    epi _ _ _ (fun y hy => by rw [← Category.assoc, hk y hy, q' y hy])
  exact congrArg ModuleCat.Hom.hom h

/-! ## Splitting a latching map -/

/-- The splitting of the latching map at `z`. -/
structure Splitting (F : I ⥤ ModuleCat.{0} R) (z : I) where
  K : ModuleCat.{0} R
  ι : ∀ y, y < z → (F.obj y ⟶ K)
  desc : ∀ (M : ModuleCat.{0} R) (g : ∀ y, y < z → (F.obj y ⟶ M)),
    (∀ y y' (h : y ≤ y') (h' : y' < z),
      F.map (homOfLE h) ≫ g y' h' = g y (lt_of_le_of_lt h h')) →
    ∃ k : K ⟶ M, ∀ y h, ι y h ≫ k = g y h
  epi : ∀ (M : ModuleCat.{0} R) (a b : K ⟶ M), (∀ y h, ι y h ≫ a = ι y h ≫ b) → a = b
  κ : K ⟶ F.obj z
  ι_κ : ∀ y (h : y < z), ι y h ≫ κ = F.map (homOfLE h.le)
  ρ : F.obj z ⟶ K
  κ_ρ : κ ≫ ρ = 𝟙 K
  N : ModuleCat.{0} R
  proj : Module.Projective R N
  π : F.obj z ⟶ N
  σ : N ⟶ F.obj z
  κ_π : κ ≫ π = 0
  π_σ : π ≫ σ + ρ ≫ κ = 𝟙 _

theorem nonempty_splitting [Finite I] (F : I ⥤ ModuleCat.{0} R) (z : I) (hL : Latch F z) :
    Nonempty (Splitting F z) := by
  classical
  let D : {y : I // y < z} ⥤ ModuleCat.{0} R :=
    (Subtype.mono_coe (fun y : I => y < z)).functor ⋙ F
  let K := colimit D
  let ι : ∀ y, y < z → (F.obj y ⟶ K) := fun y h => colimit.ι D ⟨y, h⟩
  have descK : ∀ (M : ModuleCat.{0} R) (g : ∀ y, y < z → (F.obj y ⟶ M)),
      (∀ y y' (h : y ≤ y') (h' : y' < z),
        F.map (homOfLE h) ≫ g y' h' = g y (lt_of_le_of_lt h h')) →
      ∃ k : K ⟶ M, ∀ y h, ι y h ≫ k = g y h := by
    intro M g hg
    refine ⟨colimit.desc D
      { pt := M
        ι :=
          { app := fun j => g j.1 j.2
            naturality := fun a b u => ?_ } }, fun y h => colimit.ι_desc _ _⟩
    exact (hg a.1 b.1 (leOfHom u) b.2).trans (Category.comp_id _).symm
  have epiK : ∀ (M : ModuleCat.{0} R) (a b : K ⟶ M), (∀ y h, ι y h ≫ a = ι y h ≫ b) → a = b :=
    fun M a b h => colimit.hom_ext fun j => h j.1 j.2
  obtain ⟨κ, hκ⟩ := descK (F.obj z) (fun y h => F.map (homOfLE h.le))
    (fun y y' h h' => map_le F h h'.le)
  have hιcomp : ∀ y y' (h : y ≤ y') (h' : y' < z),
      F.map (homOfLE h) ≫ ι y' h' = ι y (lt_of_le_of_lt h h') := fun y y' h h' =>
    colimit.w D (homOfLE h : (⟨y, lt_of_le_of_lt h h'⟩ : {y : I // y < z}) ⟶ ⟨y', h'⟩)
  obtain ⟨ρ, hρ, _⟩ := hL K (ModuleCat.of R PUnit) 0 (fun x => ⟨0, Subsingleton.elim _ _⟩)
    (fun y => if h : y < z then ι y h else 0) 0
    (fun y y' h h' => by
      dsimp only
      rw [dif_pos h', dif_pos (lt_of_le_of_lt h h')]
      exact hιcomp y y' h h')
    (fun y h => by rw [comp_zero, comp_zero])
  have hκρ : κ ≫ ρ = 𝟙 K := by
    apply epiK
    intro y h
    rw [← Category.assoc, hκ y h, hρ y h, dif_pos h, Category.comp_id]
  have hρκ : ∀ k : K, ρ.hom (κ.hom k) = k := fun k => by
    have h := congrArg (fun u : K ⟶ K => u.hom k) hκρ
    simpa using h
  have hker : LinearMap.range κ.hom ≤
      LinearMap.ker (LinearMap.id - κ.hom ∘ₗ ρ.hom) := by
    rintro x ⟨k, rfl⟩
    simp [hρκ]
  let N := ModuleCat.of R (F.obj z ⧸ LinearMap.range κ.hom)
  let π : F.obj z ⟶ N := ModuleCat.ofHom (LinearMap.range κ.hom).mkQ
  let σ : N ⟶ F.obj z := ModuleCat.ofHom
    ((LinearMap.range κ.hom).liftQ (LinearMap.id - κ.hom ∘ₗ ρ.hom) hker)
  have κπ : κ ≫ π = 0 := by
    ext k
    show (LinearMap.range κ.hom).mkQ (κ.hom k) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨k, rfl⟩
  have πσ : π ≫ σ + ρ ≫ κ = 𝟙 _ := by
    ext x
    show (x - κ.hom (ρ.hom x)) + κ.hom (ρ.hom x) = x
    abel
  have proj : Module.Projective R N := by
    refine Module.Projective.of_lifting_property ?_
    intro M M' _ _ _ _ q φ hq
    obtain ⟨k, k1, k2⟩ := hL (ModuleCat.of R M) (ModuleCat.of R M') (ModuleCat.ofHom q) hq
      (fun _ => 0) (π ≫ ModuleCat.ofHom φ) (fun _ _ _ _ => comp_zero)
      (fun y h => by
        rw [zero_comp, ← Category.assoc, ← hκ y h, Category.assoc (ι y h), κπ, comp_zero,
          zero_comp])
    have hκk : κ ≫ k = 0 := by
      apply epiK
      intro y h
      rw [← Category.assoc, hκ y h, k1 y h, comp_zero]
    have hle : LinearMap.range κ.hom ≤ LinearMap.ker k.hom := by
      rintro x ⟨a, rfl⟩
      have h := congrArg (fun u : K ⟶ ModuleCat.of R M => u.hom a) hκk
      simpa using h
    refine ⟨(LinearMap.range κ.hom).liftQ k.hom hle, ?_⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have h := congrArg (fun u : F.obj z ⟶ ModuleCat.of R M' => u.hom x) k2
    exact h
  exact ⟨⟨K, ι, descK, epiK, κ, hκ, ρ, hκρ, N, proj, π, σ, κπ, πσ⟩⟩

/-! ## Tensor products -/

theorem projective_tensor (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [Module.Projective R A] [Module.Projective R B] :
    Module.Projective R (A ⊗[R] B) := by
  refine Module.Projective.of_lifting_property ?_
  intro M N _ _ _ _ p g hp
  have hs : Function.Surjective (LinearMap.llcomp R B M N p) := fun k => by
    obtain ⟨l, hl⟩ := Module.projective_lifting_property p k hp
    exact ⟨l, hl⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (LinearMap.llcomp R B M N p)
    (TensorProduct.curry g) hs
  refine ⟨TensorProduct.lift h, TensorProduct.ext' fun a b => ?_⟩
  have := LinearMap.congr_fun (LinearMap.congr_fun hh a) b
  simpa using this

/-- The pushout-product lifting property. -/
theorem pushout_product {I₁ I₂ : Type} [PartialOrder I₁] [PartialOrder I₂]
    (F₁ : I₁ ⥤ ModuleCat.{0} R) (F₂ : I₂ ⥤ ModuleCat.{0} R) (z₁ : I₁) (z₂ : I₂)
    (S₁ : Splitting F₁ z₁) (S₂ : Splitting F₂ z₂)
    {M N : ModuleCat.{0} R} (p : M ⟶ N) (hp : Function.Surjective p.hom)
    (G : ∀ y₁ y₂, F₁.obj y₁ ⊗ F₂.obj y₂ ⟶ M) (f : F₁.obj z₁ ⊗ F₂.obj z₂ ⟶ N)
    (compat : ∀ y₁ y₁' y₂ y₂' (h : y₁ ≤ y₁') (h' : y₂ ≤ y₂'), y₁' ≤ z₁ → y₂' ≤ z₂ →
      (y₁' < z₁ ∨ y₂' < z₂) →
      (F₁.map (homOfLE h) ⊗ F₂.map (homOfLE h')) ≫ G y₁' y₂' = G y₁ y₂)
    (hf : ∀ y₁ y₂ (h : y₁ ≤ z₁) (h' : y₂ ≤ z₂), (y₁ < z₁ ∨ y₂ < z₂) →
      G y₁ y₂ ≫ p = (F₁.map (homOfLE h) ⊗ F₂.map (homOfLE h')) ≫ f) :
    ∃ H : F₁.obj z₁ ⊗ F₂.obj z₂ ⟶ M, H ≫ p = f ∧
      ∀ y₁ y₂ (h : y₁ ≤ z₁) (h' : y₂ ≤ z₂), (y₁ < z₁ ∨ y₂ < z₂) →
        (F₁.map (homOfLE h) ⊗ F₂.map (homOfLE h')) ≫ H = G y₁ y₂ := by
  have comp' : ∀ y₁ y₁' y₂ y₂' (h : y₁ ≤ y₁') (h' : y₂ ≤ y₂'), y₁' ≤ z₁ → y₂' ≤ z₂ →
      (y₁' < z₁ ∨ y₂' < z₂) → ∀ (a : F₁.obj y₁) (b : F₂.obj y₂),
      (G y₁' y₂').hom ((F₁.map (homOfLE h)).hom a ⊗ₜ[R] (F₂.map (homOfLE h')).hom b) =
        (G y₁ y₂).hom (a ⊗ₜ b) := by
    intro y₁ y₁' y₂ y₂' h h' l1 l2 l3 a b
    exact congrArg (fun u : F₁.obj y₁ ⊗ F₂.obj y₂ ⟶ M => u.hom (a ⊗ₜ b))
      (compat y₁ y₁' y₂ y₂' h h' l1 l2 l3)
  have comp₁ : ∀ y₁ y₁' y₂ (h : y₁ ≤ y₁'), y₁' < z₁ → y₂ ≤ z₂ →
      ∀ (a : F₁.obj y₁) (b : F₂.obj y₂),
      (G y₁' y₂).hom ((F₁.map (homOfLE h)).hom a ⊗ₜ[R] b) = (G y₁ y₂).hom (a ⊗ₜ b) := by
    intro y₁ y₁' y₂ h l1 l2 a b
    have e := comp' y₁ y₁' y₂ y₂ h le_rfl l1.le l2 (Or.inl l1) a b
    rw [map_refl] at e
    exact e
  have comp₂ : ∀ y₁ y₂ y₂' (h : y₂ ≤ y₂'), y₁ ≤ z₁ → y₂' < z₂ →
      ∀ (a : F₁.obj y₁) (b : F₂.obj y₂),
      (G y₁ y₂').hom (a ⊗ₜ[R] (F₂.map (homOfLE h)).hom b) = (G y₁ y₂).hom (a ⊗ₜ b) := by
    intro y₁ y₂ y₂' h l1 l2 a b
    have e := comp' y₁ y₁ y₂ y₂' le_rfl h l1 l2.le (Or.inr l2) a b
    rw [map_refl] at e
    exact e
  have hf' : ∀ y₁ y₂ (h : y₁ ≤ z₁) (h' : y₂ ≤ z₂), (y₁ < z₁ ∨ y₂ < z₂) →
      ∀ (a : F₁.obj y₁) (b : F₂.obj y₂), p.hom ((G y₁ y₂).hom (a ⊗ₜ b)) =
        f.hom ((F₁.map (homOfLE h)).hom a ⊗ₜ[R] (F₂.map (homOfLE h')).hom b) := by
    intro y₁ y₂ h h' l a b
    exact congrArg (fun u : F₁.obj y₁ ⊗ F₂.obj y₂ ⟶ N => u.hom (a ⊗ₜ b)) (hf y₁ y₂ h h' l)
  have κ₁ι : ∀ y (h : y < z₁) (a : F₁.obj y),
      S₁.κ.hom ((S₁.ι y h).hom a) = (F₁.map (homOfLE h.le)).hom a := fun y h a =>
    congrArg (fun u : F₁.obj y ⟶ F₁.obj z₁ => u.hom a) (S₁.ι_κ y h)
  have κ₂ι : ∀ y (h : y < z₂) (b : F₂.obj y),
      S₂.κ.hom ((S₂.ι y h).hom b) = (F₂.map (homOfLE h.le)).hom b := fun y h b =>
    congrArg (fun u : F₂.obj y ⟶ F₂.obj z₂ => u.hom b) (S₂.ι_κ y h)
  -- the two partial maps
  obtain ⟨Φ, hΦ⟩ := S₁.desc (ModuleCat.of R (F₂.obj z₂ →ₗ[R] M))
    (fun y h => ModuleCat.ofHom (TensorProduct.curry (G y z₂).hom)) (fun y y' h h' => by
      ext a b
      exact comp₁ y y' z₂ h h' le_rfl a b)
  obtain ⟨Ψ, hΨ⟩ := S₂.desc (ModuleCat.of R (F₁.obj z₁ →ₗ[R] M))
    (fun y h => ModuleCat.ofHom (TensorProduct.curry (G z₁ y).hom).flip) (fun y y' h h' => by
      ext b a
      exact comp₂ z₁ y y' h le_rfl h' a b)
  let A : S₁.K ⊗[R] F₂.obj z₂ →ₗ[R] M := TensorProduct.lift Φ.hom
  let B : F₁.obj z₁ ⊗[R] S₂.K →ₗ[R] M := TensorProduct.lift Ψ.hom.flip
  have hA : ∀ y (h : y < z₁) (a : F₁.obj y) (b : F₂.obj z₂),
      A ((S₁.ι y h).hom a ⊗ₜ b) = (G y z₂).hom (a ⊗ₜ b) := by
    intro y h a b
    have e := congrArg (fun u : F₁.obj y ⟶ ModuleCat.of R (F₂.obj z₂ →ₗ[R] M) => u.hom a)
      (hΦ y h)
    exact LinearMap.congr_fun e b
  have hB : ∀ y (h : y < z₂) (x : F₁.obj z₁) (b : F₂.obj y),
      B (x ⊗ₜ (S₂.ι y h).hom b) = (G z₁ y).hom (x ⊗ₜ b) := by
    intro y h x b
    have e := congrArg (fun u : F₂.obj y ⟶ ModuleCat.of R (F₁.obj z₁ →ₗ[R] M) => u.hom b)
      (hΨ y h)
    exact LinearMap.congr_fun e x
  have hAB : ∀ (k : S₁.K) (k' : S₂.K), B (S₁.κ.hom k ⊗ₜ k') = A (k ⊗ₜ S₂.κ.hom k') := by
    have key : (ModuleCat.ofHom (TensorProduct.curry
          (B ∘ₗ TensorProduct.map S₁.κ.hom LinearMap.id)) :
          S₁.K ⟶ ModuleCat.of R (S₂.K →ₗ[R] M)) =
        ModuleCat.ofHom (TensorProduct.curry (A ∘ₗ TensorProduct.map LinearMap.id S₂.κ.hom)) := by
      apply S₁.epi
      intro y h
      refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      have key2 : (ModuleCat.ofHom ((TensorProduct.curry
            (B ∘ₗ TensorProduct.map S₁.κ.hom LinearMap.id)) ((S₁.ι y h).hom a)) :
            S₂.K ⟶ M) =
          ModuleCat.ofHom ((TensorProduct.curry
            (A ∘ₗ TensorProduct.map LinearMap.id S₂.κ.hom)) ((S₁.ι y h).hom a)) := by
        apply S₂.epi
        intro y' h'
        refine ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
        show B (S₁.κ.hom ((S₁.ι y h).hom a) ⊗ₜ (S₂.ι y' h').hom b) =
          A ((S₁.ι y h).hom a ⊗ₜ S₂.κ.hom ((S₂.ι y' h').hom b))
        have l := comp' y z₁ y' y' h.le le_rfl le_rfl h'.le (Or.inr h') a b
        have r := comp' y y y' z₂ le_rfl h'.le h.le le_rfl (Or.inl h) a b
        rw [map_refl] at l r
        rw [κ₁ι, κ₂ι, hB, hA]
        exact l.trans r.symm
      exact congrArg ModuleCat.Hom.hom key2
    intro k k'
    exact LinearMap.congr_fun
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) k) k'
  -- the lift on the top cell
  haveI := S₁.proj
  haveI := S₂.proj
  haveI := projective_tensor (R := R) S₁.N S₂.N
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property p.hom
    (f.hom ∘ₗ TensorProduct.map S₁.σ.hom S₂.σ.hom) hp
  let H : F₁.obj z₁ ⊗[R] F₂.obj z₂ →ₗ[R] M :=
    A ∘ₗ TensorProduct.map S₁.ρ.hom LinearMap.id
      + B ∘ₗ TensorProduct.map LinearMap.id S₂.ρ.hom
      - A ∘ₗ TensorProduct.map S₁.ρ.hom (S₂.κ.hom ∘ₗ S₂.ρ.hom)
      + ℓ ∘ₗ TensorProduct.map S₁.π.hom S₂.π.hom
  have Hap : ∀ x y, H (x ⊗ₜ y) = A (S₁.ρ.hom x ⊗ₜ y) + B (x ⊗ₜ S₂.ρ.hom y)
      - A (S₁.ρ.hom x ⊗ₜ S₂.κ.hom (S₂.ρ.hom y)) + ℓ (S₁.π.hom x ⊗ₜ S₂.π.hom y) :=
    fun x y => rfl
  have ρκ₁ : ∀ k, S₁.ρ.hom (S₁.κ.hom k) = k := fun k =>
    congrArg (fun u : S₁.K ⟶ S₁.K => u.hom k) S₁.κ_ρ
  have ρκ₂ : ∀ k, S₂.ρ.hom (S₂.κ.hom k) = k := fun k =>
    congrArg (fun u : S₂.K ⟶ S₂.K => u.hom k) S₂.κ_ρ
  have πκ₁ : ∀ k, S₁.π.hom (S₁.κ.hom k) = 0 := fun k =>
    congrArg (fun u : S₁.K ⟶ S₁.N => u.hom k) S₁.κ_π
  have πκ₂ : ∀ k, S₂.π.hom (S₂.κ.hom k) = 0 := fun k =>
    congrArg (fun u : S₂.K ⟶ S₂.N => u.hom k) S₂.κ_π
  have σπ₁ : ∀ x, S₁.σ.hom (S₁.π.hom x) = x - S₁.κ.hom (S₁.ρ.hom x) := fun x =>
    eq_sub_of_add_eq (congrArg (fun u : F₁.obj z₁ ⟶ F₁.obj z₁ => u.hom x) S₁.π_σ)
  have σπ₂ : ∀ x, S₂.σ.hom (S₂.π.hom x) = x - S₂.κ.hom (S₂.ρ.hom x) := fun x =>
    eq_sub_of_add_eq (congrArg (fun u : F₂.obj z₂ ⟶ F₂.obj z₂ => u.hom x) S₂.π_σ)
  have H₁ : ∀ k y, H (S₁.κ.hom k ⊗ₜ y) = A (k ⊗ₜ y) := fun k y => by
    rw [Hap, ρκ₁, πκ₁, TensorProduct.zero_tmul, map_zero, hAB, add_zero, add_sub_cancel_right]
  have H₂ : ∀ x k, H (x ⊗ₜ S₂.κ.hom k) = B (x ⊗ₜ k) := fun x k => by
    rw [Hap, ρκ₂, πκ₂, TensorProduct.tmul_zero, map_zero, add_zero, add_sub_cancel_left]
  have pA : ∀ k y, p.hom (A (k ⊗ₜ y)) = f.hom (S₁.κ.hom k ⊗ₜ y) := by
    have key : (ModuleCat.ofHom (TensorProduct.curry (p.hom ∘ₗ A)) :
          S₁.K ⟶ ModuleCat.of R (F₂.obj z₂ →ₗ[R] N)) =
        ModuleCat.ofHom (TensorProduct.curry
          (f.hom ∘ₗ TensorProduct.map S₁.κ.hom LinearMap.id)) := by
      apply S₁.epi
      intro y h
      refine ModuleCat.hom_ext (LinearMap.ext fun a => LinearMap.ext fun b => ?_)
      show p.hom (A ((S₁.ι y h).hom a ⊗ₜ b)) = f.hom (S₁.κ.hom ((S₁.ι y h).hom a) ⊗ₜ b)
      rw [hA, κ₁ι, hf' y z₂ h.le le_rfl (Or.inl h), map_refl]
      rfl
    intro k y
    exact LinearMap.congr_fun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) k) y
  have pB : ∀ x k, p.hom (B (x ⊗ₜ k)) = f.hom (x ⊗ₜ S₂.κ.hom k) := by
    have key : (ModuleCat.ofHom (TensorProduct.curry (p.hom ∘ₗ B)).flip :
          S₂.K ⟶ ModuleCat.of R (F₁.obj z₁ →ₗ[R] N)) =
        ModuleCat.ofHom (TensorProduct.curry
          (f.hom ∘ₗ TensorProduct.map LinearMap.id S₂.κ.hom)).flip := by
      apply S₂.epi
      intro y h
      refine ModuleCat.hom_ext (LinearMap.ext fun b => LinearMap.ext fun x => ?_)
      show p.hom (B (x ⊗ₜ (S₂.ι y h).hom b)) = f.hom (x ⊗ₜ S₂.κ.hom ((S₂.ι y h).hom b))
      rw [hB, κ₂ι, hf' z₁ y le_rfl h.le (Or.inr h), map_refl]
      rfl
    intro x k
    exact LinearMap.congr_fun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key) k) x
  have pℓ : ∀ n₁ n₂, p.hom (ℓ (n₁ ⊗ₜ n₂)) = f.hom (S₁.σ.hom n₁ ⊗ₜ S₂.σ.hom n₂) :=
    fun n₁ n₂ => LinearMap.congr_fun hℓ (n₁ ⊗ₜ n₂)
  refine ⟨ModuleCat.ofHom H, ?_, ?_⟩
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    show p.hom (H (x ⊗ₜ y)) = f.hom (x ⊗ₜ y)
    rw [Hap, map_add, map_sub, map_add, pA, pB, pA, pℓ, σπ₁, σπ₂]
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub]
    abel
  · intro y₁ y₂ h h' l
    refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    show H ((F₁.map (homOfLE h)).hom a ⊗ₜ (F₂.map (homOfLE h')).hom b) = (G y₁ y₂).hom (a ⊗ₜ b)
    rcases l with l | l
    · rw [← κ₁ι y₁ l, H₁, hA]
      have e := comp' y₁ y₁ y₂ z₂ le_rfl h' h le_rfl (Or.inl l) a b
      rw [map_refl] at e
      exact e
    · rw [← κ₂ι y₂ l, H₂, hB]
      have e := comp' y₁ z₁ y₂ y₂ h le_rfl le_rfl l.le (Or.inr l) a b
      rw [map_refl] at e
      exact e

/-! ## Degreewise maps out of the super tensor product -/

local instance : (curriedTensor (ModuleCat.{0} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

/-- The inclusion of `X p ⊗ Y q` in degree `n = p + q` of `X ⊗ Y`. -/
def tι (X Y : SuperComplex R) (p q n : ℤ) (h : p + q = n) : X.X p ⊗ Y.X q ⟶ (X ⊗ Y).X n :=
  HomologicalComplex.ιMapBifunctor (SuperComplex.toLift X) (SuperComplex.toLift Y)
    (curriedTensor (ModuleCat.{0} R)) (ComplexShape.up (ULift.{0} ℤ)) (ULift.up p) (ULift.up q)
    (ULift.up n) (congrArg ULift.up h)

theorem t_ext {X Y : SuperComplex R} {n : ℤ} {A : ModuleCat.{0} R} {a b : (X ⊗ Y).X n ⟶ A}
    (h : ∀ p q (hpq : p + q = n), tι X Y p q n hpq ≫ a = tι X Y p q n hpq ≫ b) : a = b :=
  HomologicalComplex.mapBifunctor.hom_ext (K₁ := SuperComplex.toLift X)
    (K₂ := SuperComplex.toLift Y) (F := curriedTensor (ModuleCat.{0} R))
    (c := ComplexShape.up (ULift.{0} ℤ)) (j := ULift.up n) (f := a) (g := b)
    (fun i₁ i₂ hi => h i₁.down i₂.down (congrArg ULift.down hi))

/-- A map out of degree `n` of `X ⊗ Y`, given on each summand. -/
def tdesc {X Y : SuperComplex R} {n : ℤ} {A : ModuleCat.{0} R}
    (φ : ∀ p q, p + q = n → (X.X p ⊗ Y.X q ⟶ A)) : (X ⊗ Y).X n ⟶ A :=
  HomologicalComplex.mapBifunctorDesc (K₁ := SuperComplex.toLift X)
    (K₂ := SuperComplex.toLift Y) (F := curriedTensor (ModuleCat.{0} R))
    (c := ComplexShape.up (ULift.{0} ℤ)) (j := ULift.up n)
    (fun i₁ i₂ hi => φ i₁.down i₂.down (congrArg ULift.down hi))

theorem tι_tdesc {X Y : SuperComplex R} {n : ℤ} {A : ModuleCat.{0} R}
    (φ : ∀ p q, p + q = n → (X.X p ⊗ Y.X q ⟶ A)) (p q : ℤ) (h : p + q = n) :
    tι X Y p q n h ≫ tdesc φ = φ p q h :=
  HomologicalComplex.ι_mapBifunctorDesc ..

theorem tι_map {X X' Y Y' : SuperComplex R} (f : X ⟶ X') (g : Y ⟶ Y') (p q n : ℤ)
    (h : p + q = n) : tι X Y p q n h ≫ (f ⊗ g).f n = (f.f p ⊗ g.f q) ≫ tι X' Y' p q n h := by
  refine (HomologicalComplex.ι_mapBifunctorMap (SuperComplex.toLiftFunctor.map f)
    (SuperComplex.toLiftFunctor.map g) (curriedTensor (ModuleCat.{0} R))
    (ComplexShape.up (ULift.{0} ℤ)) (ULift.up p) (ULift.up q) (ULift.up n)
    (congrArg ULift.up h)).trans ?_
  rw [← Category.assoc]
  exact congrArg (fun u => u ≫ tι X' Y' p q n h)
    (MonoidalCategory.tensorHom_def (f.f p) (g.f q)).symm

/-- Degreewise split monomorphisms. -/
def DSplit {K L : SuperComplex R} (f : K ⟶ L) : Prop :=
  ∀ n, ∃ r : L.X n ⟶ K.X n, f.f n ≫ r = 𝟙 _

theorem DSplit.of_iso {K L : SuperComplex R} (e : K ≅ L) : DSplit e.hom := fun n =>
  ⟨e.inv.f n, by rw [← HomologicalComplex.comp_f, e.hom_inv_id, HomologicalComplex.id_f]⟩

theorem DSplit.id (K : SuperComplex R) : DSplit (𝟙 K) := DSplit.of_iso (Iso.refl K)

theorem DSplit.comp {K L M : SuperComplex R} {f : K ⟶ L} {g : L ⟶ M} (hf : DSplit f)
    (hg : DSplit g) : DSplit (f ≫ g) := fun n => by
  obtain ⟨r, hr⟩ := hf n
  obtain ⟨s, hs⟩ := hg n
  refine ⟨s ≫ r, ?_⟩
  rw [HomologicalComplex.comp_f, Category.assoc, ← Category.assoc (g.f n), hs, Category.id_comp, hr]

theorem DSplit.tensor {X X' Y Y' : SuperComplex R} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : DSplit f)
    (hg : DSplit g) : DSplit (f ⊗ g) := fun n => by
  choose r hr using hf
  choose s hs using hg
  refine ⟨tdesc (fun p q h => (r p ⊗ s q) ≫ tι X Y p q n h), t_ext fun p q h => ?_⟩
  rw [← Category.assoc, tι_map, Category.assoc, tι_tdesc, ← Category.assoc, ← tensor_comp, hr, hs,
    tensor_id, Category.id_comp, Category.comp_id]

theorem DSplit.tensorFamMap : ∀ (n : ℕ) {X Y : Fin n → SuperComplex R} (f : ∀ i, X i ⟶ Y i),
    (∀ i, DSplit (f i)) → DSplit (ImplicitAtlas.Full.FA.tensorFamMap n f)
  | 0, _, _, _, _ => DSplit.id _
  | n + 1, _, _, f, h =>
    DSplit.tensor (DSplit.tensorFamMap n (fun i => f i.castSucc) (fun i => h i.castSucc))
      (h (Fin.last n))

theorem DSplit.cancel {K L M : SuperComplex R} {g : L ⟶ M} (hg : DSplit g) {a b : K ⟶ L}
    (h : a ≫ g = b ≫ g) : a = b := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  obtain ⟨r, hr⟩ := hg n
  have e := congrArg (fun u : K ⟶ M => u.f n ≫ r) h
  simpa [hr] using e

/-! ## Transporting the lifting property to the strata below a stratum -/

/-- Transport along a single family of decompositions below `x`. -/
theorem latch_of_iso {I₁ : Type} [PartialOrder I₁] (F : I ⥤ SuperComplex R)
    (X : I₁ ⥤ SuperComplex R) (x : I) (x₁ : I₁) (φ : ∀ y, y ≤ x → I₁)
    (φx : φ x le_rfl = x₁)
    (mono : ∀ y z (h : y ≤ z) (hz : z ≤ x), φ y (h.trans hz) ≤ φ z hz)
    (refl : ∀ y z (hy : y ≤ x) (hz : z ≤ x), φ y hy ≤ φ z hz → y ≤ z)
    (surj : ∀ a ≤ x₁, ∃ y, ∃ hy : y ≤ x, φ y hy = a)
    (θ : ∀ y (hy : y ≤ x), F.obj y ≅ X.obj (φ y hy))
    (nat : ∀ y z (h : y ≤ z) (hz : z ≤ x), F.map (homOfLE h) ≫ (θ z hz).hom =
      (θ y (h.trans hz)).hom ≫ X.map (homOfLE (mono y z h hz)))
    (n : ℤ) (hX : Latch (X ⋙ HomologicalComplex.eval _ _ n) x₁) :
    Latch (F ⋙ HomologicalComplex.eval _ _ n) x := by
  classical
  subst φx
  intro M N p hp g f hg hf
  have natn : ∀ y z (h : y ≤ z) (hz : z ≤ x), (F.map (homOfLE h)).f n ≫ (θ z hz).hom.f n =
      (θ y (h.trans hz)).hom.f n ≫ (X.map (homOfLE (mono y z h hz))).f n := fun y z h hz => by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, nat y z h hz]
  have hinv : ∀ (e : ∀ y (hy : y ≤ x), F.obj y ≅ X.obj (φ y hy)) y hy,
      (e y hy).hom.f n ≫ (e y hy).inv.f n = 𝟙 _ := fun e y hy => by
    rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
  have hinv' : ∀ y (hy : y ≤ x), (θ y hy).inv.f n ≫ (θ y hy).hom.f n = 𝟙 _ := fun y hy => by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  have lt_iff : ∀ y (hy : y ≤ x), φ y hy < φ x le_rfl ↔ y < x := fun y hy => by
    constructor
    · intro h
      refine lt_of_le_of_ne hy (fun e => ?_)
      subst e
      exact lt_irrefl _ h
    · intro h
      refine lt_of_le_not_le (mono y x hy le_rfl) (fun h' => ?_)
      exact absurd (refl x y le_rfl hy h') (not_le_of_lt h)
  have sel : ∀ a, a < φ x le_rfl → ∃ y, ∃ hy : y < x, φ y hy.le = a := fun a ha => by
    obtain ⟨y, hy, e⟩ := surj a ha.le
    exact ⟨y, (lt_iff y hy).mp (e ▸ ha), e⟩
  choose s hs es using sel
  -- the lifts on the factor side
  let g' : ∀ a, (X ⋙ HomologicalComplex.eval _ _ n).obj a ⟶ M := fun a =>
    if ha : a < φ x le_rfl then
      eqToHom (congrArg (X ⋙ HomologicalComplex.eval _ _ n).obj (es a ha).symm) ≫
        (θ (s a ha) (hs a ha).le).inv.f n ≫ g (s a ha)
    else 0
  have gθ : ∀ y (hy : y < x), (θ y hy.le).hom.f n ≫ g' (φ y hy.le) = g y := by
    intro y hy
    have ha : φ y hy.le < φ x le_rfl := (lt_iff y hy.le).mpr hy
    have e : s _ ha = y := le_antisymm (refl _ _ (hs _ ha).le hy.le (es _ ha).le)
      (refl _ _ hy.le (hs _ ha).le (es _ ha).ge)
    have key : ∀ (y' : I) (hy' : y' ≤ x) (e' : y' = y)
        (h : (X ⋙ HomologicalComplex.eval _ _ n).obj (φ y hy.le) =
          (X ⋙ HomologicalComplex.eval _ _ n).obj (φ y' hy')),
        (θ y hy.le).hom.f n ≫ eqToHom h ≫ (θ y' hy').inv.f n ≫ g y' = g y := by
      intro y' hy' e' h
      subst e'
      rw [eqToHom_refl]
      refine (congrArg (fun u => (θ y' hy').hom.f n ≫ u) (Category.id_comp _)).trans ?_
      rw [← Category.assoc, hinv θ]
      exact Category.id_comp _
    simp only [g', dif_pos ha]
    exact key _ (hs _ ha).le e (congrArg (X ⋙ HomologicalComplex.eval _ _ n).obj (es _ ha).symm)
  obtain ⟨k, k1, k2⟩ := hX M N p hp g' ((θ x le_rfl).inv.f n ≫ f) (by
      intro a b hab hb
      have ha : a < φ x le_rfl := lt_of_le_of_lt hab hb
      have hab' : s a ha ≤ s b hb := refl _ _ (hs a ha).le (hs b hb).le (by
        rw [es a ha, es b hb]; exact hab)
      have e1 := gθ (s a ha) (hs a ha)
      have e2 := gθ (s b hb) (hs b hb)
      have e3 := hg (s a ha) (s b hb) hab' (hs b hb)
      have e4 := natn (s a ha) (s b hb) hab' (hs b hb).le
      have key : ∀ (a' b' : I₁) (ea : a' = a) (eb : b' = b) (h : a' ≤ b'),
          (X.map (homOfLE h)).f n ≫ g' b' = g' a' →
            (X.map (homOfLE hab)).f n ≫ g' b = g' a := by
        intro a' b' ea eb h H
        subst ea eb
        exact H
      refine key _ _ (es a ha) (es b hb) (mono _ _ hab' (hs b hb).le) ?_
      have main : (θ (s a ha) (hs a ha).le).hom.f n ≫
            (X.map (homOfLE (mono _ _ hab' (hs b hb).le))).f n ≫
              g' (φ (s b hb) (hs b hb).le) =
          (θ (s a ha) (hs a ha).le).hom.f n ≫ g' (φ (s a ha) (hs a ha).le) := by
        rw [← Category.assoc, ← e4, Category.assoc, e2, e1]
        exact e3
      have := congrArg (fun u => (θ (s a ha) (hs a ha).le).inv.f n ≫ u) main
      simpa only [← Category.assoc, hinv', Category.id_comp] using this)
    (by
      intro a ha
      have e1 := gθ (s a ha) (hs a ha)
      have e2 := hf (s a ha) (hs a ha)
      have e4 := natn (s a ha) x (hs a ha).le le_rfl
      have key : ∀ (a' : I₁) (ea : a' = a) (h : a' ≤ φ x le_rfl),
          g' a' ≫ p = (X.map (homOfLE h)).f n ≫ (θ x le_rfl).inv.f n ≫ f →
            g' a ≫ p = (X.map (homOfLE ha.le)).f n ≫ (θ x le_rfl).inv.f n ≫ f := by
        intro a' ea h H
        subst ea
        exact H
      refine key _ (es a ha) (mono _ _ (hs a ha).le le_rfl) ?_
      have main : (θ (s a ha) (hs a ha).le).hom.f n ≫ g' (φ (s a ha) (hs a ha).le) ≫ p =
          (θ (s a ha) (hs a ha).le).hom.f n ≫
            (X.map (homOfLE (mono _ _ (hs a ha).le le_rfl))).f n ≫ (θ x le_rfl).inv.f n ≫ f := by
        rw [← Category.assoc, e1, ← Category.assoc _ (X.map _ |>.f n), ← e4, Category.assoc,
          ← Category.assoc ((θ x le_rfl).hom.f n), hinv θ, Category.id_comp]
        exact e2
      have := congrArg (fun u => (θ (s a ha) (hs a ha).le).inv.f n ≫ u) main
      simpa only [← Category.assoc, hinv', Category.id_comp] using this)
  refine ⟨(θ x le_rfl).hom.f n ≫ k, fun y hy => ?_, ?_⟩
  · have hk := k1 (φ y hy.le) ((lt_iff y hy.le).mpr hy)
    show (F.map (homOfLE hy.le)).f n ≫ (θ x le_rfl).hom.f n ≫ k = g y
    rw [← Category.assoc, natn y x hy.le le_rfl, Category.assoc]
    exact (congrArg (fun u => (θ y hy.le).hom.f n ≫ u) hk).trans (gθ y hy)
  · rw [Category.assoc, k2, ← Category.assoc, hinv θ]
    exact Category.id_comp _

/-- Transport along a family of pairs of decompositions below `x`: the pushout-product. -/
theorem latch_of_tensor {I₁ I₂ : Type} [PartialOrder I₁] [PartialOrder I₂] [Finite I₁]
    [Finite I₂] (F : I ⥤ SuperComplex R) (X : I₁ ⥤ SuperComplex R) (Y : I₂ ⥤ SuperComplex R)
    (x : I) (x₁ : I₁) (x₂ : I₂) (φ₁ : ∀ y, y ≤ x → I₁) (φ₂ : ∀ y, y ≤ x → I₂)
    (φx₁ : φ₁ x le_rfl = x₁) (φx₂ : φ₂ x le_rfl = x₂)
    (mono₁ : ∀ y z (h : y ≤ z) (hz : z ≤ x), φ₁ y (h.trans hz) ≤ φ₁ z hz)
    (mono₂ : ∀ y z (h : y ≤ z) (hz : z ≤ x), φ₂ y (h.trans hz) ≤ φ₂ z hz)
    (refl : ∀ y z (hy : y ≤ x) (hz : z ≤ x), φ₁ y hy ≤ φ₁ z hz → φ₂ y hy ≤ φ₂ z hz → y ≤ z)
    (surj : ∀ a ≤ x₁, ∀ b ≤ x₂, ∃ y, ∃ hy : y ≤ x, φ₁ y hy = a ∧ φ₂ y hy = b)
    (θ : ∀ y (hy : y ≤ x), F.obj y ≅ X.obj (φ₁ y hy) ⊗ Y.obj (φ₂ y hy))
    (nat : ∀ y z (h : y ≤ z) (hz : z ≤ x), F.map (homOfLE h) ≫ (θ z hz).hom =
      (θ y (h.trans hz)).hom ≫
        (X.map (homOfLE (mono₁ y z h hz)) ⊗ Y.map (homOfLE (mono₂ y z h hz))))
    (hX : ∀ q, Latch (X ⋙ HomologicalComplex.eval _ _ q) x₁)
    (hY : ∀ q, Latch (Y ⋙ HomologicalComplex.eval _ _ q) x₂) (n : ℤ) :
    Latch (F ⋙ HomologicalComplex.eval _ _ n) x := by
  classical
  subst φx₁ φx₂
  intro M N p hp g f hg hf
  have natn : ∀ y z (h : y ≤ z) (hz : z ≤ x), (F.map (homOfLE h)).f n ≫ (θ z hz).hom.f n =
      (θ y (h.trans hz)).hom.f n ≫
        (X.map (homOfLE (mono₁ y z h hz)) ⊗ Y.map (homOfLE (mono₂ y z h hz))).f n :=
    fun y z h hz => by
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, nat y z h hz]
  have hinv : ∀ y (hy : y ≤ x), (θ y hy).hom.f n ≫ (θ y hy).inv.f n = 𝟙 _ := fun y hy => by
    rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
  have hinv' : ∀ y (hy : y ≤ x), (θ y hy).inv.f n ≫ (θ y hy).hom.f n = 𝟙 _ := fun y hy => by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  -- every pair below the top comes from a unique decomposition
  have sel : ∀ a b, a ≤ φ₁ x le_rfl → b ≤ φ₂ x le_rfl →
      ∃ y, ∃ hy : y ≤ x, φ₁ y hy = a ∧ φ₂ y hy = b := fun a b ha hb => surj a ha b hb
  have uniq : ∀ y z (hy : y ≤ x) (hz : z ≤ x), φ₁ y hy = φ₁ z hz → φ₂ y hy = φ₂ z hz → y = z :=
    fun y z hy hz e1 e2 => le_antisymm (refl _ _ hy hz e1.le e2.le)
      (refl _ _ hz hy e1.ge e2.ge)
  have lt_of : ∀ y (hy : y ≤ x), (φ₁ y hy < φ₁ x le_rfl ∨ φ₂ y hy < φ₂ x le_rfl) → y < x := by
    intro y hy h
    refine lt_of_le_of_ne hy (fun e => ?_)
    subst e
    rcases h with h | h <;> exact lt_irrefl _ h
  have of_lt : ∀ y (hy : y < x), φ₁ y hy.le < φ₁ x le_rfl ∨ φ₂ y hy.le < φ₂ x le_rfl := by
    intro y hy
    rcases lt_or_eq_of_le (mono₁ y x hy.le le_rfl) with h1 | h1
    · exact Or.inl h1
    rcases lt_or_eq_of_le (mono₂ y x hy.le le_rfl) with h2 | h2
    · exact Or.inr h2
    exact absurd (uniq y x hy.le le_rfl h1 h2) (ne_of_lt hy)
  have main : ∀ q r (hqr : q + r = n), ∃ H : (X.obj (φ₁ x le_rfl)).X q ⊗
        (Y.obj (φ₂ x le_rfl)).X r ⟶ M,
      H ≫ p = tι _ _ q r n hqr ≫ (θ x le_rfl).inv.f n ≫ f ∧
      ∀ y (hy : y < x), ((X.map (homOfLE (mono₁ y x hy.le le_rfl))).f q ⊗
          (Y.map (homOfLE (mono₂ y x hy.le le_rfl))).f r) ≫ H =
        tι _ _ q r n hqr ≫ (θ y hy.le).inv.f n ≫ g y := by
    intro q r hqr
    let F₁ := X ⋙ HomologicalComplex.eval _ _ q
    let F₂ := Y ⋙ HomologicalComplex.eval _ _ r
    obtain ⟨S₁⟩ := nonempty_splitting F₁ (φ₁ x le_rfl) (hX q)
    obtain ⟨S₂⟩ := nonempty_splitting F₂ (φ₂ x le_rfl) (hY r)
    let good : I₁ → I₂ → Prop := fun a b => a ≤ φ₁ x le_rfl ∧ b ≤ φ₂ x le_rfl ∧
      (a < φ₁ x le_rfl ∨ b < φ₂ x le_rfl)
    let data : ∀ y (hy : y ≤ x), F₁.obj (φ₁ y hy) ⊗ F₂.obj (φ₂ y hy) ⟶ M := fun y hy =>
      tι _ _ q r n hqr ≫ (θ y hy).inv.f n ≫ g y
    let G : ∀ a b, F₁.obj a ⊗ F₂.obj b ⟶ M := fun a b =>
      if h : ∃ y, ∃ hy : y < x, φ₁ y hy.le = a ∧ φ₂ y hy.le = b then
        eqToHom (congrArg₂ (fun u v => F₁.obj u ⊗ F₂.obj v) h.choose_spec.choose_spec.1.symm
          h.choose_spec.choose_spec.2.symm) ≫ data h.choose h.choose_spec.choose.le
      else 0
    have Gdata : ∀ y (hy : y < x), G (φ₁ y hy.le) (φ₂ y hy.le) = data y hy.le := by
      intro y hy
      have h : ∃ y', ∃ hy' : y' < x, φ₁ y' hy'.le = φ₁ y hy.le ∧ φ₂ y' hy'.le = φ₂ y hy.le :=
        ⟨y, hy, rfl, rfl⟩
      have e : h.choose = y := uniq _ _ h.choose_spec.choose.le hy.le
        h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2
      have key : ∀ (y' : I) (hy' : y' ≤ x) (e' : y' = y)
          (h : F₁.obj (φ₁ y hy.le) ⊗ F₂.obj (φ₂ y hy.le) =
            F₁.obj (φ₁ y' hy') ⊗ F₂.obj (φ₂ y' hy')),
          eqToHom h ≫ data y' hy' = data y hy.le := by
        intro y' hy' e' h'
        subst e'
        rw [eqToHom_refl, Category.id_comp]
      simp only [G, dif_pos h]
      exact key _ _ e _
    have sel' : ∀ a b, good a b → ∃ y, ∃ hy : y < x, φ₁ y hy.le = a ∧ φ₂ y hy.le = b := by
      rintro a b ⟨ha, hb, hab⟩
      obtain ⟨y, hy, e1, e2⟩ := surj a ha b hb
      exact ⟨y, lt_of y hy (by rw [e1, e2]; exact hab), e1, e2⟩
    have compat : ∀ a a' b b' (h : a ≤ a') (h' : b ≤ b'), a' ≤ φ₁ x le_rfl →
        b' ≤ φ₂ x le_rfl → (a' < φ₁ x le_rfl ∨ b' < φ₂ x le_rfl) →
        (F₁.map (homOfLE h) ⊗ F₂.map (homOfLE h')) ≫ G a' b' = G a b := by
      intro a a' b b' h h' la lb lab
      have good' : good a' b' := ⟨la, lb, lab⟩
      have good0 : good a b := ⟨h.trans la, h'.trans lb,
        lab.imp (fun u => lt_of_le_of_lt h u) (fun u => lt_of_le_of_lt h' u)⟩
      obtain ⟨y, hy, e1, e2⟩ := sel' a b good0
      obtain ⟨z, hz, e3, e4⟩ := sel' a' b' good'
      subst e1 e2 e3 e4
      have hyz : y ≤ z := refl _ _ hy.le hz.le h h'
      rw [Gdata y hy, Gdata z hz]
      have e5 := hg y z hyz hz
      have e6 := natn y z hyz hz.le
      change (F.map (homOfLE hyz)).f n ≫ g z = g y at e5
      show ((X.map (homOfLE h)).f q ⊗ (Y.map (homOfLE h')).f r) ≫
          (tι _ _ q r n hqr ≫ (θ z hz.le).inv.f n ≫ g z) =
        tι _ _ q r n hqr ≫ (θ y hy.le).inv.f n ≫ g y
      rw [← Category.assoc, ← tι_map, Category.assoc]
      congr 1
      have e7 : (X.map (homOfLE h) ⊗ Y.map (homOfLE h')).f n ≫ (θ z hz.le).inv.f n =
          (θ y hy.le).inv.f n ≫ (F.map (homOfLE hyz)).f n := by
        have := congrArg (fun u => (θ y hy.le).inv.f n ≫ u ≫ (θ z hz.le).inv.f n) e6
        simp only [Category.assoc, hinv, Category.comp_id] at this
        rw [← Category.assoc ((θ y hy.le).inv.f n) ((θ y hy.le).hom.f n), hinv',
          Category.id_comp] at this
        exact this.symm
      rw [← Category.assoc, e7, Category.assoc, e5]
    have hfG : ∀ a b (h : a ≤ φ₁ x le_rfl) (h' : b ≤ φ₂ x le_rfl),
        (a < φ₁ x le_rfl ∨ b < φ₂ x le_rfl) → G a b ≫ p =
          (F₁.map (homOfLE h) ⊗ F₂.map (homOfLE h')) ≫
            (tι _ _ q r n hqr ≫ (θ x le_rfl).inv.f n ≫ f) := by
      intro a b h h' l
      obtain ⟨y, hy, e1, e2⟩ := sel' a b ⟨h, h', l⟩
      subst e1 e2
      rw [Gdata y hy]
      have e5 := hf y hy
      have e6 := natn y x hy.le le_rfl
      change g y ≫ p = (F.map (homOfLE hy.le)).f n ≫ f at e5
      show (tι _ _ q r n hqr ≫ (θ y hy.le).inv.f n ≫ g y) ≫ p =
        ((X.map (homOfLE h)).f q ⊗ (Y.map (homOfLE h')).f r) ≫
          (tι _ _ q r n hqr ≫ (θ x le_rfl).inv.f n ≫ f)
      rw [← Category.assoc ((X.map (homOfLE h)).f q ⊗ (Y.map (homOfLE h')).f r), ← tι_map,
        Category.assoc, Category.assoc, Category.assoc, e5]
      congr 1
      have e7 : (X.map (homOfLE h) ⊗ Y.map (homOfLE h')).f n ≫ (θ x le_rfl).inv.f n =
          (θ y hy.le).inv.f n ≫ (F.map (homOfLE hy.le)).f n := by
        have := congrArg (fun u => (θ y hy.le).inv.f n ≫ u ≫ (θ x le_rfl).inv.f n) e6
        simp only [Category.assoc, hinv, Category.comp_id] at this
        rw [← Category.assoc ((θ y hy.le).inv.f n) ((θ y hy.le).hom.f n), hinv',
          Category.id_comp] at this
        exact this.symm
      rw [← Category.assoc ((X.map (homOfLE h) ⊗ Y.map (homOfLE h')).f n), e7, Category.assoc]
    obtain ⟨H, H1, H2⟩ := pushout_product F₁ F₂ _ _ S₁ S₂ p hp G
      (tι _ _ q r n hqr ≫ (θ x le_rfl).inv.f n ≫ f) compat hfG
    refine ⟨H, H1, fun y hy => ?_⟩
    exact (H2 _ _ (mono₁ y x hy.le le_rfl) (mono₂ y x hy.le le_rfl) (of_lt y hy)).trans
      (Gdata y hy)
  choose H H1 H2 using main
  refine ⟨(θ x le_rfl).hom.f n ≫ tdesc H, fun y hy => ?_, ?_⟩
  · show (F.map (homOfLE hy.le)).f n ≫ (θ x le_rfl).hom.f n ≫ tdesc H = g y
    rw [← Category.assoc, natn y x hy.le le_rfl, Category.assoc]
    have : (X.map (homOfLE (mono₁ y x hy.le le_rfl)) ⊗
          Y.map (homOfLE (mono₂ y x hy.le le_rfl))).f n ≫ tdesc H =
        (θ y hy.le).inv.f n ≫ g y := by
      refine t_ext fun q r hqr => ?_
      rw [← Category.assoc, tι_map, Category.assoc, tι_tdesc]
      exact H2 q r hqr y hy
    rw [this, ← Category.assoc, hinv, Category.id_comp]
  · have : tdesc H ≫ p = (θ x le_rfl).inv.f n ≫ f := by
      refine t_ext fun q r hqr => ?_
      rw [← Category.assoc, tι_tdesc]
      exact H1 q r hqr
    rw [Category.assoc, this, ← Category.assoc, hinv]
    exact Category.id_comp _

/-! ## Cofibrations, the mapping cylinder -/

theorem flowCofibration_of_lifting {K L : Type} [AddCommGroup K] [Module R K] [AddCommGroup L]
    [Module R L] (κ : K →ₗ[R] L)
    (h : ∀ (M N : ModuleCat.{0} R) (p : M ⟶ N), Function.Surjective p.hom →
      ∀ (g : K →ₗ[R] M) (f : L →ₗ[R] N), p.hom ∘ₗ g = f ∘ₗ κ →
        ∃ k : L →ₗ[R] M, k ∘ₗ κ = g ∧ p.hom ∘ₗ k = f) :
    flowCofibration κ := by
  constructor
  · obtain ⟨k, hk, _⟩ := h (ModuleCat.of R K) (ModuleCat.of R PUnit) 0
      (fun x => ⟨0, Subsingleton.elim _ _⟩) LinearMap.id 0
      (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)
    intro a b e
    have := congrArg k e
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hk] at this
  · refine Module.Projective.of_lifting_property ?_
    intro M N _ _ _ _ q φ hq
    obtain ⟨k, k1, k2⟩ := h (ModuleCat.of R M) (ModuleCat.of R N) (ModuleCat.ofHom q) hq
      0 (φ ∘ₗ (LinearMap.range κ).mkQ) (by
        rw [LinearMap.comp_zero, LinearMap.comp_assoc, LinearMap.range_mkQ_comp,
          LinearMap.comp_zero])
    have hle : LinearMap.range κ ≤ LinearMap.ker k := by
      rintro x ⟨a, rfl⟩
      exact LinearMap.congr_fun k1 a
    refine ⟨(LinearMap.range κ).liftQ k hle, ?_⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact LinearMap.congr_fun k2 x

theorem projective_cylinder {K L : SuperComplex R} (g : K ⟶ L) (hK : Cofibrant R K)
    (hL : Cofibrant R L) : Cofibrant R (mappingCylinder g) := fun i => by
  haveI := hK (i + 1)
  haveI := hK i
  haveI := hL i
  show Module.Projective R (cylTerm K L i)
  infer_instance

/-- The latching property at the top of the recursion, through the mapping cylinder. -/
theorem latch_of_cylinder (F : I ⥤ SuperComplex R) (x : I) {K L : SuperComplex R} (g : K ⟶ L)
    (hK : Cofibrant R K) (hL : Cofibrant R L) (α : F.obj x ≅ mappingCylinder g)
    (ι : ∀ y, y < x → (F.obj y ⟶ K))
    (hα : ∀ y (h : y < x), F.map (homOfLE h.le) ≫ α.hom = ι y h ≫ cylIncl g) (n : ℤ)
    (desc : ∀ (M : ModuleCat.{0} R) (gy : ∀ y, (F.obj y).X n ⟶ M),
      (∀ y z (h : y ≤ z), z < x → (F.map (homOfLE h)).f n ≫ gy z = gy y) →
      ∃ gt : K.X n ⟶ M, ∀ y (h : y < x), (ι y h).f n ≫ gt = gy y)
    (epi : ∀ (M : ModuleCat.{0} R) (a b : K.X n ⟶ M),
      (∀ y (h : y < x), (ι y h).f n ≫ a = (ι y h).f n ≫ b) → a = b) :
    Latch (F ⋙ HomologicalComplex.eval _ _ n) x := by
  intro M N p hp gy f hg hf
  obtain ⟨gt, hgt⟩ := desc M gy hg
  haveI := hK (n + 1)
  haveI := hL n
  have hinv : α.hom.f n ≫ α.inv.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
  have hinv' : α.inv.f n ≫ α.hom.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  let φ : cylTerm K L n →ₗ[R] N := (α.inv.f n ≫ f).hom
  let j₁ : (K.X (n + 1) × L.X n) →ₗ[R] cylTerm K L n :=
    LinearMap.prod (LinearMap.fst R _ _) (LinearMap.prod 0 (LinearMap.snd R _ _))
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property p.hom (φ ∘ₗ j₁) hp
  let k : cylTerm K L n →ₗ[R] M :=
    gt.hom ∘ₗ (LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _) +
      ℓ ∘ₗ LinearMap.prod (LinearMap.fst R _ _) (LinearMap.snd R _ _ ∘ₗ LinearMap.snd R _ _)
  have hincl : ∀ y (h : y < x), (F.map (homOfLE h.le)).f n ≫ α.hom.f n =
      (ι y h).f n ≫ (cylIncl g).f n := fun y h => by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, hα y h]
  have key : gt ≫ p = (cylIncl g).f n ≫ α.inv.f n ≫ f := by
    apply epi
    intro y h
    rw [← Category.assoc, hgt y h, ← Category.assoc ((ι y h).f n), ← hincl y h, Category.assoc,
      ← Category.assoc (α.hom.f n), hinv, Category.id_comp]
    exact hf y h
  refine ⟨α.hom.f n ≫ (ModuleCat.ofHom k : (mappingCylinder g).X n ⟶ M), fun y h => ?_, ?_⟩
  · show (F.map (homOfLE h.le)).f n ≫ α.hom.f n ≫ (ModuleCat.ofHom k : (mappingCylinder g).X n ⟶ M)
      = gy y
    rw [← Category.assoc, hincl y h, Category.assoc, ← hgt y h]
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    show gt.hom a + ℓ (0, 0) = gt.hom a
    rw [show ((0, 0) : K.X (n + 1) × L.X n) = 0 from rfl, map_zero, add_zero]
  · have : (ModuleCat.ofHom k : (mappingCylinder g).X n ⟶ M) ≫ p = α.inv.f n ≫ f := by
      refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
      obtain ⟨u, a, b⟩ := w
      show p.hom (gt.hom a + ℓ (u, b)) = φ (u, a, b)
      have h1 : p.hom (gt.hom a) = φ (0, a, 0) :=
        congrArg (fun m : K.X n ⟶ N => m.hom a) key
      have h2 : p.hom (ℓ (u, b)) = φ (u, 0, b) := LinearMap.congr_fun hℓ (u, b)
      rw [map_add, h1, h2, ← map_add]
      congr 1
      simp
    rw [Category.assoc, this, ← Category.assoc, hinv]
    exact Category.id_comp _

/-- The contracting homotopy `(x, a, b) ↦ (a, 0, 0)` of the mapping cylinder. -/
def cylH (K L : SuperComplex R) (i : ℤ) : cylTerm K L (i + 1) →ₗ[R] cylTerm K L i :=
  LinearMap.prod (LinearMap.fst R _ _ ∘ₗ LinearMap.snd R _ _) 0

theorem cylH_identity {K L : SuperComplex R} (g : K ⟶ L) (j : ℤ) (x : cylTerm K L (j + 1)) :
    ((0, 0, x.2.2 + lmap (g.f (j + 1)) x.2.1) : cylTerm K L (j + 1)) =
      cylH K L (j + 1) (cylD g (j + 1) x) + cylD g j (cylH K L j x) + x := by
  obtain ⟨u, a, b⟩ := x
  simp only [cylD_apply, cylH, LinearMap.prod_apply, Pi.prod, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [lmap] <;> abel
  · simp [lmap] <;> abel
  · simp [lmap, add_comm] <;> abel

/-- The projection of the mapping cylinder is a quasi-isomorphism. -/
theorem cylProj_isIso {K L : SuperComplex R} (g : K ⟶ L) (i : ℤ) :
    IsIso ((Hf R i).map (cylProj g)) := by
  let H : ∀ j : ℤ, (mappingCylinder g).X (j + 1) ⟶ (mappingCylinder g).X j := fun j =>
    ModuleCat.ofHom (cylH K L j)
  let hom : ∀ a b : ℤ, (mappingCylinder g).X a ⟶ (mappingCylinder g).X b := fun a b =>
    if h : b + 1 = a then eqToHom (congrArg (mappingCylinder g).X h.symm) ≫ H b else 0
  have hom_eq : ∀ j, hom (j + 1) j = H j := fun j => by
    simp only [hom, dif_pos, eqToHom_refl, Category.id_comp]
  have ht : Homotopy (cylProj g ≫ cylBase g) (𝟙 (mappingCylinder g)) :=
    { hom := hom
      zero := fun a b h => dif_neg h
      comm := fun a => by
        obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by ring⟩
        rw [dNext_eq hom (show (ComplexShape.up ℤ).Rel (j + 1) (j + 1 + 1) from rfl),
          prevD_eq hom (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), hom_eq, hom_eq,
          mappingCylinder_d, mappingCylinder_d]
        exact ModuleCat.hom_ext (LinearMap.ext fun x => cylH_identity g j x) }
  have h1 : (Hf R i).map (cylBase g) ≫ (Hf R i).map (cylProj g) = 𝟙 _ := by
    rw [← Functor.map_comp, cylProj_cylBase]
    exact CategoryTheory.Functor.map_id _ _
  have h2 : (Hf R i).map (cylProj g) ≫ (Hf R i).map (cylBase g) = 𝟙 _ := by
    rw [← Functor.map_comp]
    exact (ht.homologyMap_eq i).trans (HomologicalComplex.homologyMap_id _ _)
  exact ⟨⟨(Hf R i).map (cylBase g), h2, h1⟩⟩

end ImplicitAtlas.Full.FA.CofibrantExists
end
