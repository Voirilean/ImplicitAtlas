/-
Pardon, *The implicit atlas theorem*, Definition 6.3.2 (associativity of the exterior product):
the isomorphism of product atlases over `prodAssoc` induces a morphism of the interval diagrams
of the partial virtual cochains of `A ⊔ (B ⊔ C)` and `(A ⊔ B) ⊔ C`.
-/
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Specs.Full.VA.WeightedIntervals
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced.Basic

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedFlow (comapDiagram reindexTotal)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial
  (productGammaLeft_inv productGammaRight_inv)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced
  (card_gamma productIndex_sdiff)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Pairs of group elements for product labels -/

section GammaPair

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
  {L₁ : GA.Labels.{0,0} ι} {L₂ : GA.Labels.{0,0} κ} {L : GA.Labels.{0,0} (ι ⊕ κ)}

/-- The element of `Γ_{univ}` of product labels with the given components. -/
def gammaPair (h : L = productLabels L₁ L₂) (g₁ : GA.Gamma L₁ Finset.univ)
    (g₂ : GA.Gamma L₂ Finset.univ) : GA.Gamma L Finset.univ := by
  subst h
  exact fun c => match c with
    | ⟨Sum.inl a, _⟩ => g₁ ⟨a, Finset.mem_univ _⟩
    | ⟨Sum.inr b, _⟩ => g₂ ⟨b, Finset.mem_univ _⟩

theorem left_gammaPair (h : L = productLabels L₁ L₂) (g₁ : GA.Gamma L₁ Finset.univ)
    (g₂ : GA.Gamma L₂ Finset.univ) : productGammaLeft h (gammaPair h g₁ g₂) = g₁ := by
  subst h; rfl

theorem right_gammaPair (h : L = productLabels L₁ L₂) (g₁ : GA.Gamma L₁ Finset.univ)
    (g₂ : GA.Gamma L₂ Finset.univ) : productGammaRight h (gammaPair h g₁ g₂) = g₂ := by
  subst h; rfl

theorem gammaPair_inv (h : L = productLabels L₁ L₂) (g₁ : GA.Gamma L₁ Finset.univ)
    (g₂ : GA.Gamma L₂ Finset.univ) : gammaPair h g₁⁻¹ g₂⁻¹ = (gammaPair h g₁ g₂)⁻¹ := by
  subst h
  funext ⟨c, hc⟩
  cases c <;> rfl

end GammaPair

/-! ### Transport of dual orientation lines and of regraded complexes -/

section General

variable (R : Type) [CommRing R]

theorem dualLineMap_comm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : E ≃L[ℝ] F) (n m : ℕ) (h : n = m)
    (α : C(E, E)) (hα : Set.MapsTo α ({0}ᶜ : Set E) ({0}ᶜ : Set E))
    (β : C(F, F)) (hβ : Set.MapsTo β ({0}ᶜ : Set F) ({0}ᶜ : Set F))
    (hαβ : ∀ w, Ψ.symm (β w) = α (Ψ.symm w))
    (u : Module.Dual R ((HA.singularPair R ({0}ᶜ : Set E)).homology n)) :
    (HomologicalComplex.homologyMap (HA.pairMap R ({0}ᶜ : Set F) ({0}ᶜ : Set F) β hβ) m).hom.dualMap
        (dualLineMap (R := R) Ψ n m h u) =
      dualLineMap (R := R) Ψ n m h
        ((HomologicalComplex.homologyMap
          (HA.pairMap R ({0}ᶜ : Set E) ({0}ᶜ : Set E) α hα) n).hom.dualMap u) := by
  subst h
  have hΨ : Set.MapsTo (⟨Ψ.symm, Ψ.symm.continuous⟩ : C(F, E)) ({0}ᶜ : Set F) ({0}ᶜ : Set E) :=
    fun w hw h0 => hw (Ψ.symm.map_eq_zero_iff.mp h0)
  have key : HA.pairMap R ({0}ᶜ : Set F) ({0}ᶜ : Set F) β hβ ≫
        HA.pairMap R ({0}ᶜ : Set F) ({0}ᶜ : Set E) ⟨Ψ.symm, Ψ.symm.continuous⟩ hΨ =
      HA.pairMap R ({0}ᶜ : Set F) ({0}ᶜ : Set E) ⟨Ψ.symm, Ψ.symm.continuous⟩ hΨ ≫
        HA.pairMap R ({0}ᶜ : Set E) ({0}ᶜ : Set E) α hα := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr hαβ
  have key' := congrArg (fun k => HomologicalComplex.homologyMap k n) key
  simp only [HomologicalComplex.homologyMap_comp] at key'
  refine LinearMap.ext fun y => ?_
  exact congrArg u (CategoryTheory.congr_fun key' y)

theorem regrade_transport {C D : ChainComplex (ModuleCat.{0} R) ℕ} (φ : C ⟶ D) {m m' : ℤ}
    (hm : m' = m) (n : ℕ) (hq : m' - (n : ℤ) = m - (n : ℤ)) (x : C.X n) :
    (HA.regradeIso R m D n).hom
        ((((HA.regradeFunctor R m).obj D).XIsoOfEq hq).hom
          ((((HA.regradeFunctor R m').map φ ≫
              eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) hm)).f
            (m' - (n : ℤ))) ((HA.regradeIso R m' C n).inv x))) = φ.f n x := by
  subst hm
  rw [eqToHom_refl, Category.comp_id]
  change (HA.regradeIso R m' D n).hom
    ((HomologicalComplex.extendMap φ (ImplicitAtlas.chainIndex m')).f (m' - (n : ℤ))
      ((HA.regradeIso R m' C n).inv x)) = _
  rw [HomologicalComplex.extendMap_f φ (ImplicitAtlas.chainIndex m') (i := n)
    (i' := m' - (n : ℤ)) rfl]
  change (HA.regradeIso R m' D n).hom ((HA.regradeIso R m' D n).inv
    (φ.f n ((HA.regradeIso R m' C n).hom ((HA.regradeIso R m' C n).inv x)))) = _
  simp

theorem regrade_comm {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) {m m' : ℤ}
    (hm : m' = m) :
    eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj C) hm) ≫
        (HA.regradeFunctor R m).map f =
      (HA.regradeFunctor R m').map f ≫
        eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) hm) := by
  subst hm
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

end General

/-! ### The isomorphism of atlases over `prodAssoc` -/

section Assoc

variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z]
  [T2Space Z] {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype ι] [Fintype κ] [Fintype μ] {d e f : ℤ}
  {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e} {C : GA.Atlas Z μ f}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)} {S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f)}
  {Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f)}
  {Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f))}
  {c₁ : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}
  {c₂ : ∀ (I : Finset (ι ⊕ κ)) (J : Finset μ),
    Q.charts.space (productIndex I J) ≃ₜ P.charts.space I × C.charts.space J}
  {c₃ : ∀ (I : Finset κ) (J : Finset μ),
    S.charts.space (productIndex I J) ≃ₜ B.charts.space I × C.charts.space J}
  {c₄ : ∀ (I : Finset ι) (J : Finset (κ ⊕ μ)),
    Q'.charts.space (productIndex I J) ≃ₜ A.charts.space I × S.charts.space J}
  (p₁ : IsProductCharts A B P c₁) (p₂ : IsProductCharts P C Q c₂)
  (p₃ : IsProductCharts B C S c₃) (p₄ : IsProductCharts A S Q' c₄)

/-- `(E × F) × G ≃ E × (F × G)`, as a continuous linear equivalence. -/
def prodAssocL (E F G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ((E × F) × G) ≃L[ℝ] (E × (F × G)) :=
  { LinearEquiv.prodAssoc ℝ E F G with
    continuous_toFun := (continuous_fst.comp continuous_fst).prod_mk
      ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
    continuous_invFun := (continuous_fst.prod_mk (continuous_fst.comp continuous_snd)).prod_mk
      (continuous_snd.comp continuous_snd) }

/-- `E_{𝒜 ⊔ (ℬ ⊔ 𝒞)} ≃ E_{(𝒜 ⊔ ℬ) ⊔ 𝒞}`. -/
def assocE : GA.E Q'.lab Finset.univ ≃L[ℝ] GA.E Q.lab Finset.univ :=
  (obsE p₄.lab).symm.trans
    (((ContinuousLinearEquiv.refl ℝ (GA.E A.lab Finset.univ)).prod (obsE p₃.lab).symm).trans
      ((prodAssocL (GA.E A.lab Finset.univ) (GA.E B.lab Finset.univ)
          (GA.E C.lab Finset.univ)).symm.trans
        (((obsE p₁.lab).prod (ContinuousLinearEquiv.refl ℝ (GA.E C.lab Finset.univ))).trans
          (obsE p₂.lab))))

theorem assocE_mk (va : GA.E A.lab Finset.univ) (vb : GA.E B.lab Finset.univ)
    (vc : GA.E C.lab Finset.univ) :
    assocE p₁ p₂ p₃ p₄ (obsE p₄.lab (va, obsE p₃.lab (vb, vc))) =
      obsE p₂.lab (obsE p₁.lab (va, vb), vc) := by
  unfold assocE
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  change obsE p₂.lab (obsE p₁.lab (va, ((obsE p₃.lab).symm (obsE p₃.lab (vb, vc))).1),
    ((obsE p₃.lab).symm (obsE p₃.lab (vb, vc))).2) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem obs_decomp (v : GA.E Q'.lab Finset.univ) :
    ∃ va vb vc, v = obsE p₄.lab (va, obsE p₃.lab (vb, vc)) := by
  obtain ⟨⟨va, vs⟩, rfl⟩ := (obsE p₄.lab).surjective v
  obtain ⟨⟨vb, vc⟩, rfl⟩ := (obsE p₃.lab).surjective vs
  exact ⟨va, vb, vc, rfl⟩

theorem isAssocObsEquiv_assocE : IsAssocObsEquiv (assocE p₁ p₂ p₃ p₄) := by
  have h₁ := isProductObsEquiv_obsE p₁.lab
  have h₂ := isProductObsEquiv_obsE p₂.lab
  have h₃ := isProductObsEquiv_obsE p₃.lab
  have h₄ := isProductObsEquiv_obsE p₄.lab
  refine ⟨fun v a => ?_, fun v b => ?_, fun v c => ?_⟩
  · obtain ⟨va, vb, vc, rfl⟩ := obs_decomp p₃ p₄ v
    rw [assocE_mk]
    exact (h₂.1 (obsE p₁.lab (va, vb), vc) (Sum.inl a)).trans
      ((h₁.1 (va, vb) a).trans (h₄.1 (va, obsE p₃.lab (vb, vc)) a).symm)
  · obtain ⟨va, vb, vc, rfl⟩ := obs_decomp p₃ p₄ v
    rw [assocE_mk]
    exact (h₂.1 (obsE p₁.lab (va, vb), vc) (Sum.inr b)).trans
      ((h₁.2 (va, vb) b).trans
        ((h₃.1 (vb, vc) b).symm.trans (h₄.2 (va, obsE p₃.lab (vb, vc)) (Sum.inl b)).symm))
  · obtain ⟨va, vb, vc, rfl⟩ := obs_decomp p₃ p₄ v
    rw [assocE_mk]
    exact (h₂.2 (obsE p₁.lab (va, vb), vc) c).trans
      ((h₃.2 (vb, vc) c).symm.trans (h₄.2 (va, obsE p₃.lab (vb, vc)) (Sum.inr c)).symm)

include p₁ p₂ p₃ p₄ in
theorem dimE_assoc : GA.dimE Q'.lab Finset.univ = GA.dimE Q.lab Finset.univ := by
  rw [← VA.finrank_obstruction Q'.lab, ← VA.finrank_obstruction Q.lab]
  exact (assocE p₁ p₂ p₃ p₄).toLinearEquiv.finrank_eq

/-- The element of `Γ` for `𝒜 ⊔ (ℬ ⊔ 𝒞)` with the components of an element for
`(𝒜 ⊔ ℬ) ⊔ 𝒞`. -/
def assocGamma (γ : GA.Gamma Q.lab Finset.univ) : GA.Gamma Q'.lab Finset.univ :=
  gammaPair p₄.lab (productGammaLeft p₁.lab (productGammaLeft p₂.lab γ))
    (gammaPair p₃.lab (productGammaRight p₁.lab (productGammaLeft p₂.lab γ))
      (productGammaRight p₂.lab γ))

theorem assocGamma_inv (γ : GA.Gamma Q.lab Finset.univ) :
    assocGamma p₁ p₂ p₃ p₄ γ⁻¹ = (assocGamma p₁ p₂ p₃ p₄ γ)⁻¹ := by
  unfold assocGamma
  rw [productGammaLeft_inv p₂.lab, productGammaRight_inv p₂.lab, productGammaLeft_inv p₁.lab,
    productGammaRight_inv p₁.lab, gammaPair_inv, gammaPair_inv]

theorem assocE_rho (γ : GA.Gamma Q.lab Finset.univ) (v : GA.E Q'.lab Finset.univ) :
    assocE p₁ p₂ p₃ p₄ (GA.rhoI Q'.lab Finset.univ (assocGamma p₁ p₂ p₃ p₄ γ) v) =
      GA.rhoI Q.lab Finset.univ γ (assocE p₁ p₂ p₃ p₄ v) := by
  obtain ⟨va, vb, vc, rfl⟩ := obs_decomp p₃ p₄ v
  rw [assocE_mk, rhoI_obsE p₄.lab, rhoI_obsE p₂.lab]
  unfold assocGamma
  rw [left_gammaPair, right_gammaPair, rhoI_obsE p₃.lab, rhoI_obsE p₁.lab, left_gammaPair,
    right_gammaPair, assocE_mk]

/-- The induced homeomorphism of deformation spaces. -/
def assocD (a b : Finset ι × Finset κ × Finset μ) :
    ↥(deform Q' (tripleRight a) (tripleRight b)) ≃ₜ
      ↥(deform Q (tripleLeft a) (tripleLeft b)) :=
  (prodDeform p₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)).symm.trans
    (((Homeomorph.refl _).prodCongr (prodDeform p₃ a.2.1 b.2.1 a.2.2 b.2.2).symm).trans
      ((Homeomorph.prodAssoc _ _ _).symm.trans
        (((prodDeform p₁ a.1 b.1 a.2.1 b.2.1).prodCongr (Homeomorph.refl _)).trans
          (prodDeform p₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2))))

theorem assocD_mk (a b : Finset ι × Finset κ × Finset μ) (xa : ↥(deform A a.1 b.1))
    (xb : ↥(deform B a.2.1 b.2.1)) (xc : ↥(deform C a.2.2 b.2.2)) :
    assocD p₁ p₂ p₃ p₄ a b
        (prodDeform p₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)
          (xa, prodDeform p₃ a.2.1 b.2.1 a.2.2 b.2.2 (xb, xc))) =
      prodDeform p₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2
        (prodDeform p₁ a.1 b.1 a.2.1 b.2.1 (xa, xb), xc) := by
  change prodDeform p₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2 _ = _
  congr 1
  simp [Homeomorph.trans_apply]
  rfl

theorem deform_decomp (a b : Finset ι × Finset κ × Finset μ)
    (z : ↥(deform Q' (tripleRight a) (tripleRight b))) :
    ∃ xa xb xc, z =
      prodDeform p₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)
        (xa, prodDeform p₃ a.2.1 b.2.1 a.2.2 b.2.2 (xb, xc)) := by
  obtain ⟨⟨xa, xs⟩, h₁⟩ :=
    (prodDeform p₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)).surjective z
  obtain ⟨⟨xb, xc⟩, rfl⟩ := (prodDeform p₃ a.2.1 b.2.1 a.2.2 b.2.2).surjective xs
  exact ⟨xa, xb, xc, h₁.symm⟩

theorem assocD_fst (a b : Finset ι × Finset κ × Finset μ)
    (z : ↥(deform Q' (tripleRight a) (tripleRight b))) :
    (assocD p₁ p₂ p₃ p₄ a b z).val.1 = assocE p₁ p₂ p₃ p₄ z.val.1 := by
  obtain ⟨xa, xb, xc, rfl⟩ := deform_decomp p₃ p₄ a b z
  rw [assocD_mk]
  exact (assocE_mk p₁ p₂ p₃ p₄ xa.val.1 xb.val.1 xc.val.1).symm

theorem assocD_spec (a b : Finset ι × Finset κ × Finset μ)
    (z : ↥(deform Q' (tripleRight a) (tripleRight b))) :
    (assocD p₁ p₂ p₃ p₄ a b z).val.1 = assocE p₁ p₂ p₃ p₄ z.val.1 ∧
    (∀ i : ι, (assocD p₁ p₂ p₃ p₄ a b z).val.2.1 (Sum.inl (Sum.inl i)) =
      z.val.2.1 (Sum.inl i)) ∧
    (∀ j : κ, (assocD p₁ p₂ p₃ p₄ a b z).val.2.1 (Sum.inl (Sum.inr j)) =
      z.val.2.1 (Sum.inr (Sum.inl j))) ∧
    (∀ k : μ, (assocD p₁ p₂ p₃ p₄ a b z).val.2.1 (Sum.inr k) =
      z.val.2.1 (Sum.inr (Sum.inr k))) ∧
    (c₁ b.1 b.2.1
        (c₂ (productIndex b.1 b.2.1) b.2.2 (assocD p₁ p₂ p₃ p₄ a b z).val.2.2).1).1 =
      (c₄ b.1 (productIndex b.2.1 b.2.2) z.val.2.2).1 ∧
    (c₁ b.1 b.2.1
        (c₂ (productIndex b.1 b.2.1) b.2.2 (assocD p₁ p₂ p₃ p₄ a b z).val.2.2).1).2 =
      (c₃ b.2.1 b.2.2 (c₄ b.1 (productIndex b.2.1 b.2.2) z.val.2.2).2).1 ∧
    (c₂ (productIndex b.1 b.2.1) b.2.2 (assocD p₁ p₂ p₃ p₄ a b z).val.2.2).2 =
      (c₃ b.2.1 b.2.2 (c₄ b.1 (productIndex b.2.1 b.2.2) z.val.2.2).2).2 := by
  refine ⟨assocD_fst p₁ p₂ p₃ p₄ a b z, ?_⟩
  obtain ⟨xa, xb, xc, rfl⟩ := deform_decomp p₃ p₄ a b z
  rw [assocD_mk]
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  change (c₁ b.1 b.2.1 (c₂ (productIndex b.1 b.2.1) b.2.2
        ((c₂ (productIndex b.1 b.2.1) b.2.2).symm
          ((c₁ b.1 b.2.1).symm (xa.val.2.2, xb.val.2.2), xc.val.2.2))).1).1 =
      (c₄ b.1 (productIndex b.2.1 b.2.2) ((c₄ b.1 (productIndex b.2.1 b.2.2)).symm
        (xa.val.2.2, (c₃ b.2.1 b.2.2).symm (xb.val.2.2, xc.val.2.2)))).1 ∧
    (c₁ b.1 b.2.1 (c₂ (productIndex b.1 b.2.1) b.2.2
        ((c₂ (productIndex b.1 b.2.1) b.2.2).symm
          ((c₁ b.1 b.2.1).symm (xa.val.2.2, xb.val.2.2), xc.val.2.2))).1).2 =
      (c₃ b.2.1 b.2.2 (c₄ b.1 (productIndex b.2.1 b.2.2)
        ((c₄ b.1 (productIndex b.2.1 b.2.2)).symm
          (xa.val.2.2, (c₃ b.2.1 b.2.2).symm (xb.val.2.2, xc.val.2.2)))).2).1 ∧
    (c₂ (productIndex b.1 b.2.1) b.2.2
        ((c₂ (productIndex b.1 b.2.1) b.2.2).symm
          ((c₁ b.1 b.2.1).symm (xa.val.2.2, xb.val.2.2), xc.val.2.2))).2 =
      (c₃ b.2.1 b.2.2 (c₄ b.1 (productIndex b.2.1 b.2.2)
        ((c₄ b.1 (productIndex b.2.1 b.2.2)).symm
          (xa.val.2.2, (c₃ b.2.1 b.2.2).symm (xb.val.2.2, xc.val.2.2)))).2).2
  simp only [Homeomorph.apply_symm_apply, and_self]

theorem assocD_act (a b : Finset ι × Finset κ × Finset μ) (γ : GA.Gamma Q.lab Finset.univ)
    (z : ↥(deform Q' (tripleRight a) (tripleRight b))) :
    deformAct Q (tripleLeft a) (tripleLeft b) γ (assocD p₁ p₂ p₃ p₄ a b z) =
      assocD p₁ p₂ p₃ p₄ a b
        (deformAct Q' (tripleRight a) (tripleRight b) (assocGamma p₁ p₂ p₃ p₄ γ) z) := by
  obtain ⟨xa, xb, xc, rfl⟩ := deform_decomp p₃ p₄ a b z
  have h₄ := prodDeform_act p₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)
    (assocGamma p₁ p₂ p₃ p₄ γ) (xa, prodDeform p₃ a.2.1 b.2.1 a.2.2 b.2.2 (xb, xc))
  have h₃ := prodDeform_act p₃ a.2.1 b.2.1 a.2.2 b.2.2
    (gammaPair p₃.lab (productGammaRight p₁.lab (productGammaLeft p₂.lab γ))
      (productGammaRight p₂.lab γ)) (xb, xc)
  rw [show productGammaLeft p₄.lab (assocGamma p₁ p₂ p₃ p₄ γ) =
        productGammaLeft p₁.lab (productGammaLeft p₂.lab γ) from left_gammaPair _ _ _,
    show productGammaRight p₄.lab (assocGamma p₁ p₂ p₃ p₄ γ) =
        gammaPair p₃.lab (productGammaRight p₁.lab (productGammaLeft p₂.lab γ))
          (productGammaRight p₂.lab γ) from right_gammaPair _ _ _] at h₄
  rw [left_gammaPair, right_gammaPair] at h₃
  dsimp only at h₄
  rw [h₃] at h₄
  refine Eq.trans ?_ (((congrArg (assocD p₁ p₂ p₃ p₄ a b) h₄).trans
    (assocD_mk p₁ p₂ p₃ p₄ a b _ _ _)).symm)
  rw [assocD_mk]
  refine (prodDeform_act p₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2 γ
    (prodDeform p₁ a.1 b.1 a.2.1 b.2.1 (xa, xb), xc)).trans ?_
  have h₁ := prodDeform_act p₁ a.1 b.1 a.2.1 b.2.1 (productGammaLeft p₂.lab γ) (xa, xb)
  exact congrArg (fun w => prodDeform p₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1)
    a.2.2 b.2.2 (w, deformAct C a.2.2 b.2.2 (productGammaRight p₂.lab γ) xc)) h₁

theorem assocD_map {a b a' b' : Finset ι × Finset κ × Finset μ} (h : a ≤ a') (h' : a' ≤ b')
    (hj : b' ≤ b) (z : ↥(deform Q' (tripleRight a) (tripleRight b))) :
    deformMap Q (tripleLeft a) (tripleLeft b) (tripleLeft_strictMono.monotone h)
        (tripleLeft_strictMono.monotone h') (tripleLeft_strictMono.monotone hj)
        (assocD p₁ p₂ p₃ p₄ a b z) =
      assocD p₁ p₂ p₃ p₄ a' b'
        (deformMap Q' (tripleRight a) (tripleRight b) (tripleRight_strictMono.monotone h)
          (tripleRight_strictMono.monotone h') (tripleRight_strictMono.monotone hj) z) := by
  obtain ⟨xa, xb, xc, rfl⟩ := deform_decomp p₃ p₄ a b z
  have h₄ := prodDeform_map p₄ a.1 b.1 (productIndex a.2.1 a.2.2) (productIndex b.2.1 b.2.2)
    h.1 h'.1 hj.1 (productIndex_mono h.2.1 h.2.2) (productIndex_mono h'.2.1 h'.2.2)
    (productIndex_mono hj.2.1 hj.2.2)
    (xa, prodDeform p₃ a.2.1 b.2.1 a.2.2 b.2.2 (xb, xc))
  have h₃ := prodDeform_map p₃ a.2.1 b.2.1 a.2.2 b.2.2 h.2.1 h'.2.1 hj.2.1 h.2.2 h'.2.2 hj.2.2
    (xb, xc)
  dsimp only at h₄
  rw [h₃] at h₄
  refine Eq.trans ?_ (((congrArg (assocD p₁ p₂ p₃ p₄ a' b') h₄).trans
    (assocD_mk p₁ p₂ p₃ p₄ a' b' _ _ _)).symm)
  rw [assocD_mk]
  refine (prodDeform_map p₂ (productIndex a.1 a.2.1) (productIndex b.1 b.2.1) a.2.2 b.2.2
    (productIndex_mono h.1 h.2.1) (productIndex_mono h'.1 h'.2.1) (productIndex_mono hj.1 hj.2.1)
    h.2.2 h'.2.2 hj.2.2 (prodDeform p₁ a.1 b.1 a.2.1 b.2.1 (xa, xb), xc)).trans ?_
  have h₁ := prodDeform_map p₁ a.1 b.1 a.2.1 b.2.1 h.1 h'.1 hj.1 h.2.1 h'.2.1 hj.2.1 (xa, xb)
  exact congrArg (fun w => prodDeform p₂ (productIndex a'.1 a'.2.1) (productIndex b'.1 b'.2.1)
    a'.2.2 b'.2.2 (w, deformMap C a.2.2 b.2.2 h.2.2 h'.2.2 hj.2.2 xc)) h₁

theorem assocD_supp (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
    (hK : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val)
    (a b : Finset ι × Finset κ × Finset μ)
    (z : ↥(deform Q' (tripleRight a) (tripleRight b))) :
    assocD p₁ p₂ p₃ p₄ a b z ∈ supp Q (tripleLeft a) (tripleLeft b) KL ↔
      z ∈ supp Q' (tripleRight a) (tripleRight b) KR := by
  have h0 : (assocD p₁ p₂ p₃ p₄ a b z).val.1 = 0 ↔ z.val.1 = 0 := by
    rw [assocD_fst, ContinuousLinearEquiv.map_eq_zero_iff]
  obtain ⟨xa, xb, xc, rfl⟩ := deform_decomp p₃ p₄ a b z
  rw [assocD_mk] at h0 ⊢
  have hfL : ∀ q : (X × Y) × Z,
      GA.Foot Q.transitions ∅ (productIndex (productIndex b.1 b.2.1) b.2.2)
          ((c₂ (productIndex b.1 b.2.1) b.2.2).symm
            ((c₁ b.1 b.2.1).symm (xa.val.2.2, xb.val.2.2), xc.val.2.2)) (Q.base q) ↔
        (GA.Foot A.transitions ∅ b.1 xa.val.2.2 (A.base q.1.1) ∧
          GA.Foot B.transitions ∅ b.2.1 xb.val.2.2 (B.base q.1.2)) ∧
          GA.Foot C.transitions ∅ b.2.2 xc.val.2.2 (C.base q.2) := fun q =>
    (chart_foot_base p₂ _ _ _ _ q).trans (and_congr (chart_foot_base p₁ _ _ _ _ q.1) Iff.rfl)
  have hfR : ∀ r : X × (Y × Z),
      GA.Foot Q'.transitions ∅ (productIndex b.1 (productIndex b.2.1 b.2.2))
          ((c₄ b.1 (productIndex b.2.1 b.2.2)).symm
            (xa.val.2.2, (c₃ b.2.1 b.2.2).symm (xb.val.2.2, xc.val.2.2))) (Q'.base r) ↔
        GA.Foot A.transitions ∅ b.1 xa.val.2.2 (A.base r.1) ∧
          (GA.Foot B.transitions ∅ b.2.1 xb.val.2.2 (B.base r.2.1) ∧
            GA.Foot C.transitions ∅ b.2.2 xc.val.2.2 (C.base r.2.2)) := fun r =>
    (chart_foot_base p₄ _ _ _ _ r).trans (and_congr Iff.rfl (chart_foot_base p₃ _ _ _ _ r.2))
  constructor
  · rintro ⟨hv, q, hq, hf⟩
    refine ⟨h0.1 hv, Homeomorph.prodAssoc X Y Z q, hK ▸ Set.mem_image_of_mem _ hq, ?_⟩
    have h := (hfL q).1 hf
    exact (hfR (q.1.1, (q.1.2, q.2))).2 ⟨h.1.1, h.1.2, h.2⟩
  · rintro ⟨hv, r, hr, hf⟩
    rw [← hK] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    refine ⟨h0.2 hv, q, hq, (hfL q).2 ?_⟩
    have h := (hfR (q.1.1, (q.1.2, q.2))).1 hf
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

/-! ### The comparison of the partial complexes -/

variable (R : Type) [CommRing R] (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
  (hK : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val)

include hK in
theorem assocD_mapsTo (a b : Finset ι × Finset κ × Finset μ) :
    Set.MapsTo (⟨assocD p₁ p₂ p₃ p₄ a b, (assocD p₁ p₂ p₃ p₄ a b).continuous⟩ :
        C(↥(deform Q' (tripleRight a) (tripleRight b)),
          ↥(deform Q (tripleLeft a) (tripleLeft b))))
      (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ
      (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ :=
  fun z hz hc => hz ((assocD_supp p₁ p₂ p₃ p₄ KL KR hK a b z).1 hc)

/-- The map of pairs of deformation spaces. -/
def rawMap (a b : Finset ι × Finset κ × Finset μ) :
    HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ ⟶
      HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ :=
  HA.pairMap R _ _ ⟨assocD p₁ p₂ p₃ p₄ a b, (assocD p₁ p₂ p₃ p₄ a b).continuous⟩
    (assocD_mapsTo p₁ p₂ p₃ p₄ KL KR hK a b)

/-- The transport of the dual orientation line. -/
def lineMap : Module.Dual R (GA.ObsLine Q'.lab Finset.univ R) →ₗ[R]
    Module.Dual R (GA.ObsLine Q.lab Finset.univ R) :=
  dualLineMap (R := R) (assocE p₁ p₂ p₃ p₄) _ _ (dimE_assoc p₁ p₂ p₃ p₄)

theorem lineMap_action (γ : GA.Gamma Q.lab Finset.univ) :
    dualObs R Q.lab Finset.univ γ ∘ₗ lineMap p₁ p₂ p₃ p₄ R =
      lineMap p₁ p₂ p₃ p₄ R ∘ₗ dualObs R Q'.lab Finset.univ (assocGamma p₁ p₂ p₃ p₄ γ) := by
  refine LinearMap.ext fun u => ?_
  change dualObs R Q.lab Finset.univ γ (lineMap p₁ p₂ p₃ p₄ R u) =
    lineMap p₁ p₂ p₃ p₄ R (dualObs R Q'.lab Finset.univ (assocGamma p₁ p₂ p₃ p₄ γ) u)
  unfold dualObs GA.obsLineAction
  rw [← assocGamma_inv]
  refine dualLineMap_comm R (assocE p₁ p₂ p₃ p₄) _ _ (dimE_assoc p₁ p₂ p₃ p₄) _ _ _ _
    (fun w => ?_) u
  apply (assocE p₁ p₂ p₃ p₄).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change GA.rhoI Q.lab Finset.univ γ⁻¹ w =
    assocE p₁ p₂ p₃ p₄ (GA.rhoI Q'.lab Finset.univ (assocGamma p₁ p₂ p₃ p₄ γ⁻¹)
      ((assocE p₁ p₂ p₃ p₄).symm w))
  rw [assocE_rho, ContinuousLinearEquiv.apply_symm_apply]

theorem rawMap_equivariant (a b : Finset ι × Finset κ × Finset μ)
    (γ : GA.Gamma Q.lab Finset.univ) :
    deformChainAct Q' R (tripleRight a) (tripleRight b) KR (assocGamma p₁ p₂ p₃ p₄ γ) ≫
        rawMap p₁ p₂ p₃ p₄ R KL KR hK a b =
      rawMap p₁ p₂ p₃ p₄ R KL KR hK a b ≫
        deformChainAct Q R (tripleLeft a) (tripleLeft b) KL γ := by
  unfold rawMap deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun z => (assocD_act p₁ p₂ p₃ p₄ a b γ z).symm)

theorem rawMap_invariant (a b : Finset ι × Finset κ × Finset μ) (n : ℕ)
    (w : (HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ).X n ⊗[R]
      Module.Dual R (GA.ObsLine Q'.lab Finset.univ R))
    (hw : ∀ g, diagonal R Q'.lab Finset.univ
      (HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ)
      (deformChainAct Q' R (tripleRight a) (tripleRight b) KR) n g w = w)
    (γ : GA.Gamma Q.lab Finset.univ) :
    diagonal R Q.lab Finset.univ (HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ)
        (deformChainAct Q R (tripleLeft a) (tripleLeft b) KL) n γ
        (TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom
          (lineMap p₁ p₂ p₃ p₄ R) w) =
      TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom
        (lineMap p₁ p₂ p₃ p₄ R) w := by
  have h₁ : ((deformChainAct Q R (tripleLeft a) (tripleLeft b) KL γ).f n).hom ∘ₗ
        ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom =
      ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom ∘ₗ
        ((deformChainAct Q' R (tripleRight a) (tripleRight b) KR
          (assocGamma p₁ p₂ p₃ p₄ γ)).f n).hom :=
    congrArg (fun k => (k.f n).hom)
      (rawMap_equivariant p₁ p₂ p₃ p₄ R KL KR hK a b γ).symm
  have hz := hw (assocGamma p₁ p₂ p₃ p₄ γ)
  unfold diagonal at hz ⊢
  conv_rhs => rw [← hz]
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply
    (TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom (lineMap p₁ p₂ p₃ p₄ R)),
    ← TensorProduct.map_comp, h₁, lineMap_action]

/-- The comparison on invariant twisted chains. -/
def chainMap (a b : Finset ι × Finset κ × Finset μ) :
    twistedChains Q' R (tripleRight a) (tripleRight b) KR ⟶
      twistedChains Q R (tripleLeft a) (tripleLeft b) KL where
  f n :=
    letI : AddCommGroup ↥(fixedPart R Q'.lab Finset.univ
        (HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ)
        (deformChainAct Q' R (tripleRight a) (tripleRight b) KR) n) :=
      Module.addCommMonoidToAddCommGroup R
    letI : AddCommGroup ↥(fixedPart R Q.lab Finset.univ
        (HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ)
        (deformChainAct Q R (tripleLeft a) (tripleLeft b) KL) n) :=
      Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom (LinearMap.restrict
      (TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom (lineMap p₁ p₂ p₃ p₄ R))
      (p := fixedPart R Q'.lab Finset.univ
        (HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ)
        (deformChainAct Q' R (tripleRight a) (tripleRight b) KR) n)
      (q := fixedPart R Q.lab Finset.univ
        (HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ)
        (deformChainAct Q R (tripleLeft a) (tripleLeft b) KL) n)
      (fun w hw γ => rawMap_invariant p₁ p₂ p₃ p₄ R KL KR hK a b n w hw γ))
  comm' := by
    intro n m _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R Q.lab Finset.univ
      (HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ)
      (deformChainAct Q R (tripleLeft a) (tripleLeft b) KL) m
    change TensorProduct.map
          ((HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ).d n m).hom LinearMap.id
          (TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom
            (lineMap p₁ p₂ p₃ p₄ R) (fixedVal R Q'.lab Finset.univ _ _ n z)) =
        TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f m).hom (lineMap p₁ p₂ p₃ p₄ R)
          (TensorProduct.map
            ((HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ).d n m).hom
            LinearMap.id (fixedVal R Q'.lab Finset.univ _ _ n z))
    have h : ((HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ).d n m).hom ∘ₗ
          ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom =
        ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f m).hom ∘ₗ
          ((HA.singularPair R (supp Q' (tripleRight a) (tripleRight b) KR)ᶜ).d n m).hom :=
      congrArg ModuleCat.Hom.hom ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).comm n m)
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply
      (TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f m).hom (lineMap p₁ p₂ p₃ p₄ R)),
      ← TensorProduct.map_comp, h, LinearMap.id_comp, LinearMap.comp_id]

theorem chainMap_val (a b : Finset ι × Finset κ × Finset μ) (n : ℕ)
    (z : (twistedChains Q' R (tripleRight a) (tripleRight b) KR).X n) :
    fixedVal R Q.lab Finset.univ _ _ n ((chainMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n z) =
      TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom (lineMap p₁ p₂ p₃ p₄ R)
        (fixedVal R Q'.lab Finset.univ _ _ n z) := rfl

theorem chainMap_natural {a b a' b' : Finset ι × Finset κ × Finset μ} (h : a ≤ a')
    (h' : a' ≤ b') (hj : b' ≤ b) :
    twistedTransfer Q' R (tripleRight a) (tripleRight b) (tripleRight_strictMono.monotone h)
          (tripleRight_strictMono.monotone h') (tripleRight_strictMono.monotone hj) KR ≫
        chainMap p₁ p₂ p₃ p₄ R KL KR hK a' b' =
      chainMap p₁ p₂ p₃ p₄ R KL KR hK a b ≫
        twistedTransfer Q R (tripleLeft a) (tripleLeft b) (tripleLeft_strictMono.monotone h)
          (tripleLeft_strictMono.monotone h') (tripleLeft_strictMono.monotone hj) KL := by
  have e : rawTransfer Q' R (tripleRight a) (tripleRight b) (tripleRight_strictMono.monotone h)
          (tripleRight_strictMono.monotone h') (tripleRight_strictMono.monotone hj) KR ≫
        rawMap p₁ p₂ p₃ p₄ R KL KR hK a' b' =
      rawMap p₁ p₂ p₃ p₄ R KL KR hK a b ≫
        rawTransfer Q R (tripleLeft a) (tripleLeft b) (tripleLeft_strictMono.monotone h)
          (tripleLeft_strictMono.monotone h') (tripleLeft_strictMono.monotone hj) KL := by
    unfold rawMap rawTransfer
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr (fun z => (assocD_map p₁ p₂ p₃ p₄ h h' hj z).symm)
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply fixedVal_injective R Q.lab Finset.univ
    (HA.singularPair R (supp Q (tripleLeft a') (tripleLeft b') KL)ᶜ)
    (deformChainAct Q R (tripleLeft a') (tripleLeft b') KL) n
  change TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a' b').f n).hom
        (lineMap p₁ p₂ p₃ p₄ R)
        (TensorProduct.map ((rawTransfer Q' R (tripleRight a) (tripleRight b)
          (tripleRight_strictMono.monotone h) (tripleRight_strictMono.monotone h')
          (tripleRight_strictMono.monotone hj) KR).f n).hom LinearMap.id
          (fixedVal R Q'.lab Finset.univ _ _ n z)) =
      TensorProduct.map ((rawTransfer Q R (tripleLeft a) (tripleLeft b)
          (tripleLeft_strictMono.monotone h) (tripleLeft_strictMono.monotone h')
          (tripleLeft_strictMono.monotone hj) KL).f n).hom LinearMap.id
        (TensorProduct.map ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom
          (lineMap p₁ p₂ p₃ p₄ R) (fixedVal R Q'.lab Finset.univ _ _ n z))
  have e' : ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a' b').f n).hom ∘ₗ
        ((rawTransfer Q' R (tripleRight a) (tripleRight b)
          (tripleRight_strictMono.monotone h) (tripleRight_strictMono.monotone h')
          (tripleRight_strictMono.monotone hj) KR).f n).hom =
      ((rawTransfer Q R (tripleLeft a) (tripleLeft b)
          (tripleLeft_strictMono.monotone h) (tripleLeft_strictMono.monotone h')
          (tripleLeft_strictMono.monotone hj) KL).f n).hom ∘ₗ
        ((rawMap p₁ p₂ p₃ p₄ R KL KR hK a b).f n).hom :=
    congrArg (fun k => (k.f n).hom) e
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply
    (TensorProduct.map _ LinearMap.id), ← TensorProduct.map_comp, e', LinearMap.id_comp,
    LinearMap.comp_id]

include p₁ p₂ p₃ p₄ in
theorem degree_assoc :
    d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ) =
      d + e + f + (GA.dimE Q.lab Finset.univ : ℤ) := by
  rw [dimE_assoc p₁ p₂ p₃ p₄]
  ring

/-- The component of the comparison on the partial virtual cochains. -/
def component (a b : Finset ι × Finset κ × Finset μ) :
    (partialRel Q' R (tripleRight a) (tripleRight b)).obj KR ⟶
      (partialRel Q R (tripleLeft a) (tripleLeft b)).obj KL :=
  (HA.regradeFunctor R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))).map
      (chainMap p₁ p₂ p₃ p₄ R KL KR hK a b) ≫
    eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj
      (twistedChains Q R (tripleLeft a) (tripleLeft b) KL)) (degree_assoc p₁ p₂ p₃ p₄))

theorem component_isAssocPartial (a b : Finset ι × Finset κ × Finset μ) :
    IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ KL KR a b
      (component p₁ p₂ p₃ p₄ R KL KR hK a b) := by
  refine ⟨assocE p₁ p₂ p₃ p₄,
    ⟨assocD p₁ p₂ p₃ p₄ a b, (assocD p₁ p₂ p₃ p₄ a b).continuous⟩,
    assocD_mapsTo p₁ p₂ p₃ p₄ KL KR hK a b, dimE_assoc p₁ p₂ p₃ p₄,
    isAssocObsEquiv_assocE p₁ p₂ p₃ p₄, fun z => assocD_spec p₁ p₂ p₃ p₄ a b z, fun n x => ?_⟩
  refine (congrArg (fun w => fixedVal R Q.lab Finset.univ
    (HA.singularPair R (supp Q (tripleLeft a) (tripleLeft b) KL)ᶜ)
    (deformChainAct Q R (tripleLeft a) (tripleLeft b) KL) n w)
    (regrade_transport R (chainMap p₁ p₂ p₃ p₄ R KL KR hK a b)
      (degree_assoc p₁ p₂ p₃ p₄) n (by rw [degree_assoc p₁ p₂ p₃ p₄]) x)).trans ?_
  rfl

theorem component_natural {a b a' b' : Finset ι × Finset κ × Finset μ} (h : a ≤ a')
    (h' : a' ≤ b') (hj : b' ≤ b) :
    (relTransfer Q' R (tripleRight a) (tripleRight b) (tripleRight_strictMono.monotone h)
          (tripleRight_strictMono.monotone h') (tripleRight_strictMono.monotone hj)).app KR ≫
        component p₁ p₂ p₃ p₄ R KL KR hK a' b' =
      component p₁ p₂ p₃ p₄ R KL KR hK a b ≫
        (relTransfer Q R (tripleLeft a) (tripleLeft b) (tripleLeft_strictMono.monotone h)
          (tripleLeft_strictMono.monotone h') (tripleLeft_strictMono.monotone hj)).app KL := by
  change (HA.regradeFunctor R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))).map
        (twistedTransfer Q' R (tripleRight a) (tripleRight b)
          (tripleRight_strictMono.monotone h) (tripleRight_strictMono.monotone h')
          (tripleRight_strictMono.monotone hj) KR) ≫
      ((HA.regradeFunctor R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))).map
          (chainMap p₁ p₂ p₃ p₄ R KL KR hK a' b') ≫
        eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj
          (twistedChains Q R (tripleLeft a') (tripleLeft b') KL)) (degree_assoc p₁ p₂ p₃ p₄))) =
    ((HA.regradeFunctor R (d + (e + f) + (GA.dimE Q'.lab Finset.univ : ℤ))).map
          (chainMap p₁ p₂ p₃ p₄ R KL KR hK a b) ≫
        eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj
          (twistedChains Q R (tripleLeft a) (tripleLeft b) KL)) (degree_assoc p₁ p₂ p₃ p₄))) ≫
      (HA.regradeFunctor R (d + e + f + (GA.dimE Q.lab Finset.univ : ℤ))).map
        (twistedTransfer Q R (tripleLeft a) (tripleLeft b)
          (tripleLeft_strictMono.monotone h) (tripleLeft_strictMono.monotone h')
          (tripleLeft_strictMono.monotone hj) KL)
  rw [Category.assoc, regrade_comm R _ (degree_assoc p₁ p₂ p₃ p₄), ← Category.assoc,
    ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, chainMap_natural p₁ p₂ p₃ p₄ R KL KR hK h h' hj]

include p₁ p₂ p₃ p₄ in
theorem card_assoc (s : Finset ι × Finset κ × Finset μ) :
    Nat.card (GA.Gamma Q.lab (tripleLeft s)) = Nat.card (GA.Gamma Q'.lab (tripleRight s)) := by
  unfold tripleLeft tripleRight
  rw [p₂.lab, card_gamma P C, p₁.lab, card_gamma A B, p₄.lab, card_gamma A S, p₃.lab,
    card_gamma B C, mul_assoc]

include p₁ p₂ p₃ p₄ in
theorem weight_assoc (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
    (b c : Finset ι × Finset κ × Finset μ) :
    transitionWeight Q'.lab R hQ' (tripleRight b) (tripleRight c) =
      transitionWeight Q.lab R hQ (tripleLeft b) (tripleLeft c) := by
  have hL : tripleLeft b \ tripleLeft c =
      tripleLeft (b.1 \ c.1, b.2.1 \ c.2.1, b.2.2 \ c.2.2) := by
    simp only [tripleLeft, productIndex_sdiff]
  have hR : tripleRight b \ tripleRight c =
      tripleRight (b.1 \ c.1, b.2.1 \ c.2.1, b.2.2 \ c.2.2) := by
    simp only [tripleRight, productIndex_sdiff]
  have h₁ := transitionWeight_spec Q'.lab R hQ' (tripleRight b) (tripleRight c)
  have h₂ := transitionWeight_spec Q.lab R hQ (tripleLeft b) (tripleLeft c)
  rw [hR, ← card_assoc p₁ p₂ p₃ p₄] at h₁
  rw [hL] at h₂
  linear_combination transitionWeight Q.lab R hQ (tripleLeft b) (tripleLeft c) * h₁ -
    transitionWeight Q'.lab R hQ' (tripleRight b) (tripleRight c) * h₂

/-- The morphism of interval diagrams induced by the isomorphism of atlases. -/
def comparison (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R) :
    HA.DiagramHom
      (comapDiagram (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
        (relDiagram Q' R hQ' KR))
      (comapDiagram (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
        (relDiagram Q R hQ KL)) where
  app a b _ := component p₁ p₂ p₃ p₄ R KL KR hK a b
  naturality {a b c g} h i l r := by
    change (transitionWeight Q'.lab R hQ' (tripleRight b) (tripleRight g) •
          (relTransfer Q' R (tripleRight a) (tripleRight b)
            (tripleRight_strictMono.monotone l) (tripleRight_strictMono.monotone i)
            (tripleRight_strictMono.monotone r)).app KR) ≫
        component p₁ p₂ p₃ p₄ R KL KR hK c g =
      component p₁ p₂ p₃ p₄ R KL KR hK a b ≫
        (transitionWeight Q.lab R hQ (tripleLeft b) (tripleLeft g) •
          (relTransfer Q R (tripleLeft a) (tripleLeft b)
            (tripleLeft_strictMono.monotone l) (tripleLeft_strictMono.monotone i)
            (tripleLeft_strictMono.monotone r)).app KL)
    rw [weight_assoc p₁ p₂ p₃ p₄ R hQ hQ', Linear.smul_comp, Linear.comp_smul,
      component_natural p₁ p₂ p₃ p₄ R KL KR hK l i r]

end Assoc

/-! ### Main theorem -/

theorem proved
    {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
    [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
    (R : Type) [CommRing R] (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
    (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
    (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
    (c₁ : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (c₂ : ∀ (I : Finset (ι ⊕ κ)) (J : Finset μ),
      Q.charts.space (productIndex I J) ≃ₜ P.charts.space I × C.charts.space J)
    (c₃ : ∀ (I : Finset κ) (J : Finset μ),
      S.charts.space (productIndex I J) ≃ₜ B.charts.space I × C.charts.space J)
    (c₄ : ∀ (I : Finset ι) (J : Finset (κ ⊕ μ)),
      Q'.charts.space (productIndex I J) ≃ₜ A.charts.space I × S.charts.space J)
    (p₁ : IsProductCharts A B P c₁) (p₂ : IsProductCharts P C Q c₂)
    (p₃ : IsProductCharts B C S c₃) (p₄ : IsProductCharts A S Q' c₄)
    (hQ : GA.UnitsAt Q.lab R) (hQ' : GA.UnitsAt Q'.lab R)
    (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z)))
    (h : Homeomorph.prodAssoc X Y Z '' KL.val = KR.val) :
    ∃ v : HA.DiagramHom
        (comapDiagram (tripleRight (ι := ι) (κ := κ) (μ := μ)) tripleRight_strictMono
          (relDiagram Q' R hQ' KR))
        (comapDiagram (tripleLeft (ι := ι) (κ := κ) (μ := μ)) tripleLeft_strictMono
          (relDiagram Q R hQ KL)),
      ∀ (a b : Finset ι × Finset κ × Finset μ) (hab : a ≤ b),
        IsAssocPartial A B C P S Q Q' c₁ c₂ c₃ c₄ KL KR a b (v.app a b hab) :=
  ⟨comparison p₁ p₂ p₃ p₄ R KL KR h hQ hQ',
    fun a b _ => component_isAssocPartial p₁ p₂ p₃ p₄ R KL KR h a b⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Comparison
end
