import ImplicitAtlas.Impl.Full.EQ.MFCellObs.Model
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical TensorProduct
namespace ImplicitAtlas.Impl.Full.EQ.MFCellObs
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.FA.AugmentedCoherence
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 4000
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
open CellSteps
variable {R : Type} [CommRing R]
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawFace
open ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepLawAssoc

variable {a b c u v t t' : Term R}

/-- Two faces. The raw one-step comparison uses the composite datum on the other side. -/
theorem twoFaces (f : Face a u) (g : Face u t) (i : Face a v) (j : Face v t')
    (ht : t = t') (hinj : Function.Injective t.coord.read)
    (hr : ∀ x, HEq (g.r (f.r x)) (j.r (i.r x)))
    (hp : HEq (j.step.φ.comp i.step.φ) (g.step.φ.comp f.step.φ))
    (he : HEq (i.step.e.trans j.step.e) (f.step.e.trans g.step.e)) :
    HEq (f.hom ≫ g.hom) (i.hom ≫ j.hom) := by
  subst t'
  obtain ⟨σ,hσ⟩ := (f.coord.comp g.coord).matching (i.coord.comp j.coord)
    (fun x => eq_of_heq (hr x)) hinj (eq_of_heq hp) (eq_of_heq he)
  letI := a.order
  letI := u.order
  letI := v.order
  letI := t.order
  apply heq_of_eq
  apply HomologicalComplex.Hom.ext
  funext k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases a.splitInput x with rfl | ⟨p,h⟩
  · simp only [map_zero]
  have h₁ := f.dim
  have h₂ := g.dim
  have h₃ := i.dim
  have h₄ := j.dim
  have hx : k = (u.m : ℤ) - (p + f.step.degree : ℕ) := by omega
  have hy : k = (v.m : ℤ) - (p + i.step.degree : ℕ) := by omega
  have hz : k = (t.m : ℤ) - (p + f.step.degree + g.step.degree : ℕ) := by omega
  have hz' : k = (t.m : ℤ) - (p + i.step.degree + j.step.degree : ℕ) := by omega
  have hd : p + i.step.degree + j.step.degree = p + f.step.degree + g.step.degree := by omega
  have hc : (i.step.comp j.step).degree = i.step.degree + j.step.degree := by
    show ∑ l : i.N ⊕ j.N, ((i.step.comp j.step).seed l).obs.dim = _
    rw [Fintype.sum_sum_type]
    rfl
  let en := finSumFinEquiv.symm.trans (Equiv.sumCongr i.en j.en)
  have ha := faceFace R f.step g.step (i.step.comp j.step) σ hσ f.en g.en en p (by omega)
  have hb := faceFace R i.step j.step (i.step.comp j.step) (Equiv.refl _)
    ⟨rfl,rfl, fun _ => rfl, fun _ v w h => by rw [show w = v from funext fun k => eq_of_heq (h k)],
      fun _ v w h => by rw [show w = v from funext fun k => eq_of_heq (h k)]⟩
    i.en j.en en p (by omega)
  apply t.read_injective hz
  change t.read hz ((g.hom.f k).hom ((f.hom.f k).hom x)) =
    t.read hz ((j.hom.f k).hom ((i.hom.f k).hom x))
  rw [g.eval hx hz, f.eval h hx, ← t.read_cast hz' hz hd, j.eval hy hz', i.eval h hy]
  have hL := LinearMap.congr_fun ha (a.read h x)
  have hR := LinearMap.congr_fun hb (a.read h x)
  simp only [LinearMap.comp_apply] at hL hR
  unfold stepCanonical
  rw [← hL, ← hR, ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Composite.cast_cast]

theorem mixedLeft (f : Face a u) (p₀ : ProdStep a b v) (p₁ : ProdStep u b t)
    (g : Face v t') (ht : t = t') (hinj : Function.Injective t.coord.read)
    (hr : ∀ x, HEq (p₁.r (Sum.map f.r id x)) (g.r (p₀.r x)))
    (hp : HEq (g.step.φ.comp p₀.μ) (p₁.μ.comp (prodHom f.step.φ (FaceIndex.Hom.id b.Y.toFaceIndex))))
    (he : ∀ x : a.A ⊕ₗ b.A, HEq (g.step.e (p₀.step.e x))
      (p₁.step.e (toLex (Sum.map f.step.e id (ofLex x))))) :
    HEq (HA.tensorMap f.hom (𝟙 b.cx) ≫ p₁.hom) (p₀.hom ≫ g.hom) := by
  subst t'
  letI := a.order
  letI := b.order
  letI := u.order
  letI := v.order
  letI := t.order
  have left := (f.coord.timesRight b.coord b.T g.step.φ g.step.valid).comp p₁.coord
  obtain ⟨σ,hσ⟩ := left.matching (p₀.coord.comp g.coord)
    (fun x => eq_of_heq (hr x)) hinj (by
      change g.step.φ.comp p₀.step.φ = p₁.step.φ.comp g.step.φ
      rw [p₀.triv,p₁.triv]
      rfl) (Function.Embedding.ext fun x => eq_of_heq (he x))
  apply heq_of_eq
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => TensorProduct.ext' fun x y => ?_
  obtain ⟨⟨k,l⟩,e⟩ := ij
  rcases a.splitInput x with rfl | ⟨p,h⟩
  · simp only [TensorProduct.zero_tmul,map_zero]
  rcases b.splitInput y with rfl | ⟨q,h'⟩
  · simp only [TensorProduct.tmul_zero,map_zero]
  change k + l = n at e
  change k = (a.m : ℤ) - p at h
  change l = (b.m : ℤ) - q at h'
  have d₁ := f.dim
  have d₂ := g.dim
  have d₃ := p₀.dim
  have d₄ := p₁.dim
  have hu : k = (u.m : ℤ) - (p + f.step.degree : ℕ) := by omega
  have hv : n = (v.m : ℤ) - (p + q + p₀.step.degree : ℕ) := by omega
  have hz : n = (t.m : ℤ) - ((p + f.step.degree) + q + p₁.step.degree : ℕ) := by omega
  have hz' : n = (t.m : ℤ) - (p + q + p₀.step.degree + g.step.degree : ℕ) := by omega
  have hd : p + q + p₀.step.degree + g.step.degree =
      (p + f.step.degree) + q + p₁.step.degree := by omega
  have law := faceProdLeftLaw R b.T b.F f.step p₀.μ p₀.valid p₁.μ p₁.valid
    g.step.φ g.step.valid p₀.step p₁.step g.step σ (eq_of_heq hp) hσ
    f.en p₁.en p₀.en g.en p q hd
  have hh := LinearMap.congr_fun law (a.read h x ⊗ₜ[R] b.read h' y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.smul_apply] at hh
  have hm : (HA.tensorMap f.hom (𝟙 b.cx)).f n
      (HA.tensorIn a.cx b.cx n k l e (x ⊗ₜ[R] y)) =
      HA.tensorIn u.cx b.cx n k l e (((f.hom.f k).hom x) ⊗ₜ[R] y) :=
    HA.tensorMapAux_in f.hom (𝟙 b.cx) n k l e x y
  apply t.read_injective hz
  change t.read hz ((p₁.hom.f n).hom ((HA.tensorMap f.hom (𝟙 b.cx)).f n
      (HA.tensorIn a.cx b.cx n k l e (x ⊗ₜ[R] y)))) =
    t.read hz ((g.hom.f n).hom ((p₀.hom.f n).hom (HA.tensorIn a.cx b.cx n k l e (x ⊗ₜ[R] y))))
  rw [hm, p₁.eval hu h' e hz, f.eval h hu, ← t.read_cast hz' hz hd, g.eval hv hz', p₀.eval h h' e hv]
  unfold stepCanonical stepCanonicalProd
  rw [hh, map_smul, map_smul, smul_smul, d₁]
  congr 1
  exact sign_left a.m b.m q f.step.degree


theorem mixedRight (f : Face b u) (p₀ : ProdStep a b v) (p₁ : ProdStep a u t)
    (g : Face v t') (ht : t = t') (hinj : Function.Injective t.coord.read)
    (hr : ∀ x, HEq (p₁.r (Sum.map id f.r x)) (g.r (p₀.r x)))
    (hp : HEq (g.step.φ.comp p₀.μ) (p₁.μ.comp (prodHom (FaceIndex.Hom.id a.Y.toFaceIndex) f.step.φ)))
    (he : ∀ x : a.A ⊕ₗ b.A, HEq (g.step.e (p₀.step.e x))
      (p₁.step.e (toLex (Sum.map id f.step.e (ofLex x))))) :
    HEq (HA.tensorMap (𝟙 a.cx) f.hom ≫ p₁.hom) (p₀.hom ≫ g.hom) := by
  subst t'
  letI := a.order
  letI := b.order
  letI := u.order
  letI := v.order
  letI := t.order
  have left := (f.coord.timesLeft a.coord a.T g.step.φ g.step.valid).comp p₁.coord
  obtain ⟨σ,hσ⟩ := left.matching (p₀.coord.comp g.coord)
    (fun x => eq_of_heq (hr x)) hinj (by
      change g.step.φ.comp p₀.step.φ = p₁.step.φ.comp g.step.φ
      rw [p₀.triv,p₁.triv]
      rfl) (Function.Embedding.ext fun x => eq_of_heq (he x))
  apply heq_of_eq
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => TensorProduct.ext' fun x y => ?_
  obtain ⟨⟨k,l⟩,e⟩ := ij
  rcases a.splitInput x with rfl | ⟨p,h⟩
  · simp only [TensorProduct.zero_tmul,map_zero]
  rcases b.splitInput y with rfl | ⟨q,h'⟩
  · simp only [TensorProduct.tmul_zero,map_zero]
  change k + l = n at e
  change k = (a.m : ℤ) - p at h
  change l = (b.m : ℤ) - q at h'
  have d₁ := f.dim
  have d₂ := g.dim
  have d₃ := p₀.dim
  have d₄ := p₁.dim
  have hu : l = (u.m : ℤ) - (q + f.step.degree : ℕ) := by omega
  have hv : n = (v.m : ℤ) - (p + q + p₀.step.degree : ℕ) := by omega
  have hz : n = (t.m : ℤ) - (p + (q + f.step.degree) + p₁.step.degree : ℕ) := by omega
  have hz' : n = (t.m : ℤ) - (p + q + p₀.step.degree + g.step.degree : ℕ) := by omega
  have hd : p + q + p₀.step.degree + g.step.degree =
      p + (q + f.step.degree) + p₁.step.degree := by omega
  have law := faceProdRightLaw R a.T a.F f.step p₀.μ p₀.valid p₁.μ p₁.valid
    g.step.φ g.step.valid p₀.step p₁.step g.step σ (eq_of_heq hp) hσ
    f.en p₁.en p₀.en g.en p q hd
  have hh := LinearMap.congr_fun law (a.read h x ⊗ₜ[R] b.read h' y)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.smul_apply] at hh
  have hm : (HA.tensorMap (𝟙 a.cx) f.hom).f n
      (HA.tensorIn a.cx b.cx n k l e (x ⊗ₜ[R] y)) =
      HA.tensorIn a.cx u.cx n k l e (x ⊗ₜ[R] ((f.hom.f l).hom y)) :=
    HA.tensorMapAux_in (𝟙 a.cx) f.hom n k l e x y
  apply t.read_injective hz
  change t.read hz ((p₁.hom.f n).hom ((HA.tensorMap (𝟙 a.cx) f.hom).f n
      (HA.tensorIn a.cx b.cx n k l e (x ⊗ₜ[R] y)))) =
    t.read hz ((g.hom.f n).hom ((p₀.hom.f n).hom (HA.tensorIn a.cx b.cx n k l e (x ⊗ₜ[R] y))))
  rw [hm, p₁.eval h hu e hz, f.eval h' hu, ← t.read_cast hz' hz hd, g.eval hv hz', p₀.eval h h' e hv]
  unfold stepCanonical stepCanonicalProd
  rw [hh, map_smul, map_smul, d₁, sign_right]


/-- Associativity before the exterior shuffle. -/
theorem threeProducts (f : ProdStep a b u) (g : ProdStep u c t)
    (i : ProdStep b c v) (j : ProdStep a v t')
    (ht : t = t') (hinj : Function.Injective t.coord.read)
    (hr : ∀ x, HEq (g.r (Sum.map f.r id x))
      (j.r (Sum.map id i.r (Equiv.sumAssoc _ _ _ x))))
    (hp : HEq (g.μ.comp (prodHom f.μ (FaceIndex.Hom.id c.Y.toFaceIndex)))
      ((j.μ.comp (prodHom (FaceIndex.Hom.id a.Y.toFaceIndex) i.μ)).comp
        (FaceIndex.assoc a.Y.toFaceIndex b.Y.toFaceIndex c.Y.toFaceIndex)))
    (he : ∀ x : (a.A ⊕ₗ b.A) ⊕ₗ c.A,
      HEq (j.step.e (toLex (Sum.map id i.step.e (ofLex
        (letI := a.order; letI := b.order; letI := c.order;
          OrderIso.sumLexAssoc a.A b.A c.A x)))))
        (g.step.e (toLex (Sum.map f.step.e id (ofLex x))))) :
    HEq ((assocIso a.cx b.cx c.cx).inv ≫ HA.tensorMap f.hom (𝟙 c.cx) ≫ g.hom)
      (HA.tensorMap (𝟙 a.cx) i.hom ≫ j.hom) := by
  subst t'
  letI := a.order
  letI := b.order
  letI := c.order
  letI := u.order
  letI := v.order
  letI := t.order
  let ψ := FaceIndex.Hom.id t.Y.toFaceIndex
  have hψ := valid_id t.Y
  have left := (f.coord.timesRight c.coord c.T ψ hψ).comp g.coord
  have right := (tracksAssoc a.coord b.coord c.coord a.T b.T c.T ψ hψ).comp
    ((i.coord.timesLeft a.coord a.T ψ hψ).comp j.coord)
  obtain ⟨σ,hσ⟩ := left.matching right (fun x => eq_of_heq (hr x)) hinj (by
    change (j.step.φ.comp ψ).comp ψ = g.step.φ.comp ψ
    rw [g.triv,j.triv]
    rfl) (Function.Embedding.ext fun x => eq_of_heq (he x))
  apply heq_of_eq
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  let L := ((assocIso a.cx b.cx c.cx).inv ≫ HA.tensorMap f.hom (𝟙 c.cx) ≫ g.hom).f n
  let M := (HA.tensorMap (𝟙 a.cx) i.hom ≫ j.hom).f n
  refine right_induction (A := a.cx) (B := b.cx) (C := c.cx) (n := n)
    (P := fun w => L.hom w = M.hom w) (by simp only [map_zero])
    (fun x y hx hy => by simp only [map_add,hx,hy]) (fun l m k h x y z => ?_) w
  rcases a.splitInput x with rfl | ⟨p,hx⟩
  · simp only [TensorProduct.zero_tmul,map_zero]
  rcases b.splitInput y with rfl | ⟨q,hy⟩
  · simp only [TensorProduct.zero_tmul,TensorProduct.tmul_zero,map_zero]
  rcases c.splitInput z with rfl | ⟨r,hz⟩
  · simp only [TensorProduct.tmul_zero,map_zero]
  have d₁ := f.dim
  have d₂ := g.dim
  have d₃ := i.dim
  have d₄ := j.dim
  have hu : l+m = (u.m : ℤ) - (p + q + f.step.degree : ℕ) := by omega
  have hv : m+k = (v.m : ℤ) - (q + r + i.step.degree : ℕ) := by omega
  have hT : n = (t.m : ℤ) - (p + q + f.step.degree + r + g.step.degree : ℕ) := by omega
  have hT' : n = (t.m : ℤ) - (p + (q + r + i.step.degree) + j.step.degree : ℕ) := by omega
  have hd : p + (q + r + i.step.degree) + j.step.degree =
      p + q + f.step.degree + r + g.step.degree := by omega
  have law := prodAssocLaw R a.T b.T c.T a.F b.F c.F
    f.μ f.valid f.step g.μ g.valid g.step i.μ i.valid i.step j.μ j.valid j.step
    g.μ g.valid j.μ j.valid ψ hψ ψ hψ ψ hψ σ (by rw [f.triv]; rfl)
    (by rw [i.triv]; rfl) (eq_of_heq hp) hσ f.en g.en i.en j.en p q r hd
  have hh := LinearMap.congr_fun law ((a.read hx x ⊗ₜ[R] b.read hy y) ⊗ₜ[R] c.read hz z)
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.smul_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul] at hh
  apply t.read_injective hT
  have e : l+m+k=n := by omega
  change t.read hT ((g.hom.f n).hom (HA.tensorMapAux f.hom (𝟙 c.cx) n
    (bwdAux a.cx b.cx c.cx n (HA.tensorIn a.cx (HA.tensorCx b.cx c.cx) n l (m+k) h
      (x ⊗ₜ[R] HA.tensorIn b.cx c.cx (m+k) m k rfl (y ⊗ₜ[R] z)))))) =
    t.read hT ((j.hom.f n).hom (HA.tensorMapAux (𝟙 a.cx) i.hom n
      (HA.tensorIn a.cx (HA.tensorCx b.cx c.cx) n l (m+k) h
        (x ⊗ₜ[R] HA.tensorIn b.cx c.cx (m+k) m k rfl (y ⊗ₜ[R] z)))))
  rw [bwdAux_gen a.cx b.cx c.cx n (l+m) l m k (m+k) rfl e rfl h,
    HA.tensorMapAux_in, HA.tensorMapAux_in]
  simp only [HomologicalComplex.id_f,ModuleCat.hom_id,LinearMap.id_apply]
  rw [g.eval hu hz e hT, f.eval hx hy rfl hu, ← t.read_cast hT' hT hd,
    j.eval hx hv h hT', i.eval hy hz rfl hv]
  unfold stepCanonicalProd
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  simp only [map_smul, hh, smul_smul]
  rw [← mul_assoc, d₁, d₃]
  congr 1
  exact sign_assoc a.m b.m c.m q r f.step.degree i.step.degree
end ImplicitAtlas.Impl.Full.EQ.MFCellObs
end

