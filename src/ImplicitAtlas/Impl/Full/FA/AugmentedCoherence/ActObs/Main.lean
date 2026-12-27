import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Face.Obs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator.Basic
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

/-!
The action of `H` on the augmented obstruction complexes of (7.3.3): naturality, unit,
multiplicativity, and compatibility with the face and product maps.

Pardon, arXiv:1309.2370v6, Definition 7.2.4, Definition 7.3.3 and Remark 7.5.4.

Each map of obstruction complexes (restriction of `u`, face, product) multiplies by the fixed
fundamental cycle of the added obstruction spaces along an injection of index sets, and the action
of `g` is the transport along a bijection of index sets which adds nothing.  Both composites of a
square are therefore such multiplications, and they agree as soon as the two injections agree.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs

open ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.FaceObs
open ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.ResolutionPullback.Atlas
  (TransSlot translate_faceStratum translate_prodStratum barAct_base_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced
  (tensorHom ezArrow_natural)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Associator
  (reindexTotal_id reindexTotal_comp ezArrow_reindex)

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### Transport of twisted chains with the degree of the dual line rewritten -/

section Chains

variable {E F G E' F' G' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']

def trwc (α : E ≃L[ℝ] E') (p : ℕ) {d d' : ℕ} (hd : d = d') : Tw R E p d →ₗ[R] Tw R E' p d' :=
  TensorProduct.map ((pm R α).f p).hom' (dualCast R α hd)

theorem trwc_rfl (α : E ≃L[ℝ] E') (p d : ℕ) (x : Tw R E p d) :
    trwc R α p (rfl : d = d) x = trw R α p d x := by
  have h : dualCast R α (rfl : d = d) = dualTr R α d := by
    refine LinearMap.ext fun u => LinearMap.ext fun t => ?_
    unfold dualCast dualTr
    simp
  unfold trwc trw
  rw [h]

theorem dualTr_comp (α : E ≃L[ℝ] F) (β : F ≃L[ℝ] G) (p : ℕ)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p)) :
    dualTr R β p (dualTr R α p u) = dualTr R (α.trans β) p u := by
  have h : pm R β.symm ≫ pm R α.symm = pm R (α.trans β).symm := pm_comp R β.symm α.symm
  have h' := congrArg (fun k : singularPair R ({0}ᶜ : Set G) ⟶ singularPair R ({0}ᶜ : Set E) =>
    HomologicalComplex.homologyMap k p) h
  simp only [HomologicalComplex.homologyMap_comp] at h'
  apply LinearMap.ext
  intro t
  exact congrArg u (ConcreteCategory.congr_hom h' t)

theorem trw_trw (α : E ≃L[ℝ] F) (β : F ≃L[ℝ] G) (p d : ℕ) (x : Tw R E p d) :
    trw R β p d (trw R α p d x) = trw R (α.trans β) p d x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a u =>
    rw [trw_tmul, trw_tmul, trw_tmul, dualTr_comp]
    congr 1
    exact congrArg (fun k : singularPair R ({0}ᶜ : Set E) ⟶ singularPair R ({0}ᶜ : Set G) =>
      (k.f p).hom' a) (pm_comp R α β)

theorem trwc_trwc (α : E ≃L[ℝ] F) (β : F ≃L[ℝ] G) (γ : E ≃L[ℝ] G) (h : ∀ x, β (α x) = γ x)
    (p : ℕ) {d d' d'' : ℕ} (h₁ : d = d') (h₂ : d' = d'') (x : Tw R E p d) :
    trwc R β p h₂ (trwc R α p h₁ x) = trwc R γ p (h₁.trans h₂) x := by
  obtain rfl : γ = α.trans β := ContinuousLinearEquiv.ext (funext fun x => (h x).symm)
  subst h₁ h₂
  rw [trwc_rfl, trwc_rfl, trwc_rfl, trw_trw]

theorem tprod_trwc (Φ : (E × F) ≃L[ℝ] G) (Φ' : (E' × F') ≃L[ℝ] G') (α : E ≃L[ℝ] E')
    (β : F ≃L[ℝ] F') (γ : G ≃L[ℝ] G') (hγ : ∀ e f, γ (Φ (e, f)) = Φ' (α e, β f))
    {p q n d d' f f' g g' : ℕ} (hd : d = d') (hf : f = f') (hg : g = g') (h : p + q = n)
    (k : d + f = g) (k' : d' + f' = g') (he : Module.finrank ℝ E = d)
    (hf0 : Module.finrank ℝ F = f) (he' : Module.finrank ℝ E' = d')
    (hf' : Module.finrank ℝ F' = f') (x : Tw R E p d) (y : Tw R F q f) :
    tprod R Φ' h k' he' hf' (trwc R α p hd x) (trwc R β q hf y) =
      trwc R γ n hg (tprod R Φ h k he hf0 x y) := by
  subst hd hf hg
  rw [trwc_rfl, trwc_rfl, trwc_rfl]
  exact tprod_trw R Φ Φ' α β γ hγ h k he hf0 he' hf' x y

end Chains

/-! ### Obstruction chains -/

section Vector

variable {ι κ μ ν : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ν]
  {L : GA.Labels.{0, 0} ι} {I : Finset ι} {M : GA.Labels.{0, 0} κ} {K : Finset κ}
  {N : GA.Labels.{0, 0} μ} {J : Finset μ} {M' : GA.Labels.{0, 0} ν} {K' : Finset ν}

theorem cv_vt' (ψ : FinIso L I M K) (n : ℤ) (p : ℕ) (h : (GA.dimE L I : ℤ) - p = n)
    (h' : (GA.dimE M K : ℤ) - p = n) (x : (vectorMinus R L I).X n) :
    cv R M K n p h' (((vectorTransport ψ R).f n).hom x) =
      trwc R (obsEq ψ) p (dimE_eq ψ) (cv R L I n p h x) :=
  cv_vt R ψ n p h h' x

/-- Two composites of transports with the same effect on the obstruction spaces agree. -/
theorem vt_square (ψ₁ : FinIso L I M K) (ψ₂ : FinIso M K N J) (χ₁ : FinIso L I M' K')
    (χ₂ : FinIso M' K' N J) (h : ∀ v, obsEq ψ₂ (obsEq ψ₁ v) = obsEq χ₂ (obsEq χ₁ v)) :
    vectorTransport ψ₁ R ≫ vectorTransport ψ₂ R =
      vectorTransport χ₁ R ≫ vectorTransport χ₂ R := by
  refine hom_ext_cv R fun n p p' hp hp' x => ?_
  have d₁ := dimE_eq ψ₁
  have d₂ := dimE_eq ψ₂
  have d₃ := dimE_eq χ₁
  obtain rfl : p = p' := by omega
  have e₁ : (GA.dimE M K : ℤ) - p = n := by omega
  have e₂ : (GA.dimE M' K' : ℤ) - p = n := by omega
  change cv R N J n p hp' (((vectorTransport ψ₂ R).f n).hom
      (((vectorTransport ψ₁ R).f n).hom x)) =
    cv R N J n p hp' (((vectorTransport χ₂ R).f n).hom (((vectorTransport χ₁ R).f n).hom x))
  rw [cv_vt' R ψ₂ n p e₁ hp', cv_vt' R ψ₁ n p hp e₁, cv_vt' R χ₂ n p e₂ hp',
    cv_vt' R χ₁ n p hp e₂,
    trwc_trwc R (obsEq ψ₁) (obsEq ψ₂) ((obsEq ψ₁).trans (obsEq ψ₂)) (fun _ => rfl),
    trwc_trwc R (obsEq χ₁) (obsEq χ₂) ((obsEq ψ₁).trans (obsEq ψ₂)) (fun v => (h v).symm)]

/-- The exterior product (4.2.7) of obstruction chains of arbitrary degrees, on twisted chains. -/
theorem cv_vectorProduct {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0, 0} ι)
    (S : Set ι) [Fintype ↥S] (i j n : ℤ) (hij : i + j = n) (p q : ℕ)
    (hi : (GA.dimE (L.restrict S) Finset.univ : ℤ) - p = i)
    (hj : (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - q = j)
    (hn : (GA.dimE L Finset.univ : ℤ) - (p + q : ℕ) = n)
    (x : (vectorMinus R (L.restrict S) Finset.univ).X i)
    (y : (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    cv R L Finset.univ n (p + q) hn
        (((vectorProduct R L S).f n).hom (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y))) =
      HA.shiftSign R ((GA.dimE (L.restrict S) Finset.univ : ℤ) * j) •
        tprod R (adjoinEquiv L S) (rfl : p + q = p + q) (adjoin_dimE L S)
          (finrank_obstruction _ _) (finrank_obstruction _ _)
          (cv R (L.restrict S) Finset.univ i p hi x)
          (cv R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) j q hj y) := by
  set a := (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
    (vectorChains R (L.restrict S) Finset.univ) p).hom
      (HA.castX (vectorMinus R (L.restrict S) Finset.univ) hi.symm x) with ha
  set b := (HA.regradeIso R (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).hom
      (HA.castX (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) hj.symm y)
    with hb
  have hx : HA.castX (vectorMinus R (L.restrict S) Finset.univ) hi.symm x =
      (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
        (vectorChains R (L.restrict S) Finset.univ) p).inv a :=
    (Iso.hom_inv_id_apply (HA.regradeIso R (GA.dimE (L.restrict S) Finset.univ : ℤ)
      (vectorChains R (L.restrict S) Finset.univ) p) _).symm
  have hy : HA.castX (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) hj.symm
      y = (HA.regradeIso R (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
        (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q).inv b :=
    (Iso.hom_inv_id_apply (HA.regradeIso R
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
      (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) q) _).symm
  have hd := adjoin_dimE L S
  have hc := tensorIn_castX R _ _ _ (vectorProduct R L S) (n := n) (i := i) (j := j)
    hi.symm hj.symm hn.symm hij (by push_cast; omega) x y
  rw [hx, hy] at hc
  have hP := DeformationProduct.productMap_component R L S
    ({0}ᶜ : Set (GA.E (L.restrict S) Finset.univ))
    (fun γ => GA.rhoMap (L.restrict S) Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo (L.restrict S) Finset.univ γ)
    ({0}ᶜ : Set (GA.E L Finset.univ))
    (fun γ => GA.rhoMap L Finset.univ γ) (fun γ => GA.rhoMap_mapsTo L Finset.univ γ)
    ⟨adjoinEquiv L S, (adjoinEquiv L S).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv L S))
    (fun γ y v => Adjoin.vec_action S L y v γ) (GA.dimE (L.restrict S) Finset.univ : ℤ)
    (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)
    (GA.dimE L Finset.univ : ℤ) (by exact_mod_cast (adjoin_dimE L S).symm)
    p q a b
  have hs : (GA.dimE (L.restrict S) Finset.univ : ℤ) *
      ((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - q) =
      (GA.dimE (L.restrict S) Finset.univ : ℤ) * j := by rw [hj]
  rw [hs] at hP
  change fixedVal R L Finset.univ (vectorPair R L Finset.univ) (vectorAction R L Finset.univ)
    (p + q)
    ((HA.regradeIso R (GA.dimE L Finset.univ : ℤ) (vectorChains R L Finset.univ) (p + q)).hom
      (HA.castX (vectorMinus R L Finset.univ) hn.symm
        (((vectorProduct R L S).f n).hom (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y))))) = _
  rw [hc]
  refine hP.trans ?_
  congr 1
  change DeformationProduct.rawPair R L S _ _ _ _ p q
      (cv R (L.restrict S) Finset.univ i p hi x)
      (cv R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) j q hj y) =
    tprod R (adjoinEquiv L S) _ _ _ _ (cv R (L.restrict S) Finset.univ i p hi x)
      (cv R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) j q hj y)
  generalize cv R (L.restrict S) Finset.univ i p hi x = u
  generalize cv R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) j q hj y = v
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | tmul c φ =>
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul d ψ => rfl

/-- The exterior product (4.2.7) commutes with transports. -/
theorem vp_natural {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    (L : GA.Labels.{0, 0} ι) (S : Set ι) [Fintype ↥S] (M : GA.Labels.{0, 0} κ) (T : Set κ)
    [Fintype ↥T] (α : FinIso (L.restrict S) Finset.univ (M.restrict T) Finset.univ)
    (γ : FinIso L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) M
      (Finset.univ \ GA.upSet T Finset.univ : Finset κ))
    (β : FinIso L Finset.univ M Finset.univ)
    (hβ : ∀ u w, adjoinEquiv M T (obsEq α u, obsEq γ w) = obsEq β (adjoinEquiv L S (u, w))) :
    HA.tensorMap (vectorTransport α R) (vectorTransport γ R) ≫ vectorProduct R M T =
      vectorProduct R L S ≫ vectorTransport β R := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ⟨⟨i, j⟩, hij⟩ => ?_
  refine TensorProduct.ext' fun x y => ?_
  change ((vectorProduct R M T).f n).hom
      (HA.tensorMapAux (vectorTransport α R) (vectorTransport γ R) n
        (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y))) =
    ((vectorTransport β R).f n).hom
      (((vectorProduct R L S).f n).hom (HA.tensorIn _ _ n i j hij (x ⊗ₜ[R] y)))
  rw [HA.tensorMapAux_in]
  have dα := dimE_eq α
  have dγ := dimE_eq γ
  have dβ := dimE_eq β
  by_cases hi : (GA.dimE (L.restrict S) Finset.univ : ℤ) - i < 0
  · have hx : x = 0 :=
      ConcreteCategory.congr_hom ((vectorMinus_zero R (L.restrict S) Finset.univ i hi).eq_of_src
        (𝟙 _) 0) x
    simp only [hx, map_zero, TensorProduct.zero_tmul]
  by_cases hj : (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - j < 0
  · have hy : y = 0 :=
      ConcreteCategory.congr_hom ((vectorMinus_zero R L
        (Finset.univ \ GA.upSet S Finset.univ : Finset ι) j hj).eq_of_src (𝟙 _) 0) y
    simp only [hy, map_zero, TensorProduct.tmul_zero]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (GA.dimE (L.restrict S) Finset.univ : ℤ) - p = i :=
    ⟨((GA.dimE (L.restrict S) Finset.univ : ℤ) - i).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ,
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - q = j :=
    ⟨((GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - j).toNat, by omega⟩
  have hd := adjoin_dimE L S
  have hd' := adjoin_dimE M T
  have hn : (GA.dimE L Finset.univ : ℤ) - (p + q : ℕ) = n := by push_cast; omega
  have hp' : (GA.dimE (M.restrict T) Finset.univ : ℤ) - p = i := by omega
  have hq' : (GA.dimE M (Finset.univ \ GA.upSet T Finset.univ : Finset κ) : ℤ) - q = j := by
    omega
  have hn' : (GA.dimE M Finset.univ : ℤ) - (p + q : ℕ) = n := by push_cast; omega
  apply cv_injective R M Finset.univ n (p + q) hn'
  rw [cv_vectorProduct R M T i j n hij p q hp' hq' hn', cv_vt' R β n (p + q) hn hn',
    cv_vectorProduct R L S i j n hij p q hp hq hn, cv_vt' R α i p hp hp',
    cv_vt' R γ j q hq hq', map_smul]
  have hs : (GA.dimE (M.restrict T) Finset.univ : ℤ) = GA.dimE (L.restrict S) Finset.univ := by
    exact_mod_cast dα.symm
  rw [hs]
  congr 1
  exact tprod_trwc R (adjoinEquiv L S) (adjoinEquiv M T) (obsEq α) (obsEq γ) (obsEq β)
    (fun u w => (hβ u w).symm) _ _ _ _ _ _ _ _ _ _ _ _

/-- A transport which is the identity on the obstruction spaces adds no obstruction spaces. -/
theorem isAdded_vt {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    (s : (c : κ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0)
    (ψ : LabelIso L M) (hobs : ∀ a v, HEq (ψ.obs a v) v) [Fintype ↥(Set.range ψ.idx)] :
    IsAdded R L M s ψ.idx
      (vectorTransport (ψ.fin Finset.univ Finset.univ (fun _ => by simp)) R) := by
  set χ := ψ.fin Finset.univ Finset.univ (fun _ => by simp) with hχ
  have hJ : (Finset.univ \ GA.upSet (Set.range ψ.idx) Finset.univ : Finset κ) = ∅ :=
    Finset.eq_empty_of_forall_not_mem fun a ha =>
      (mem_compl_up _ a).1 ha (ψ.idx.surjective a)
  have h0 := finrank_empty M _ hJ
  have : Subsingleton (GA.E M (Finset.univ \ GA.upSet (Set.range ψ.idx) Finset.univ :
      Finset κ)) := Module.finrank_zero_iff.1 h0
  let Φ₀ : (GA.E M Finset.univ ×
      GA.E M (Finset.univ \ GA.upSet (Set.range ψ.idx) Finset.univ : Finset κ))
      ≃L[ℝ] GA.E M Finset.univ :=
    ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.fst ℝ _ _)
      (ContinuousLinearMap.inl ℝ _ _) (fun x => Prod.ext rfl (Subsingleton.elim _ _))
      (fun _ => rfl)
  have hΦ₀ : ∀ e g, Φ₀ (e, g) = e := fun _ _ => rfl
  let Φ := (prodEq (obsEq χ) (ContinuousLinearEquiv.refl ℝ
    (GA.E M (Finset.univ \ GA.upSet (Set.range ψ.idx) Finset.univ : Finset κ)))).trans Φ₀
  have hΦ : ∀ e g, Φ (e, g) = obsEq χ e := fun _ _ => rfl
  refine ⟨Φ, fun e g c => ?_, fun e g a m => ?_, ?_⟩
  · rw [hΦ]
    have e1 : (⟨ψ.idx c, Finset.mem_univ _⟩ : (Finset.univ : Finset κ)) =
        χ.idx ⟨c, Finset.mem_univ _⟩ := rfl
    rw [e1, obsEq_apply]
    exact hobs c _
  · rw [hJ] at m
    exact absurd m (Finset.not_mem_empty _)
  · intro n p p' h h' hp hd x
    have hw : topVal R M _ (cycleProd R M s
        (Finset.univ \ GA.upSet (Set.range ψ.idx) Finset.univ)) =
        castTop R (dim_empty M _ hJ) (unitTop R h0) := by
      rw [cycleProd_empty R M s _ hJ, topVal_unitV]
    rw [hw]
    have key : ∀ (q : ℕ) (hq0 : 0 = q) (hp : p + q = p')
        (hd : GA.dimE L Finset.univ + q = GA.dimE M Finset.univ)
        (hq : Module.finrank ℝ (GA.E M (Finset.univ \ GA.upSet (Set.range ψ.idx) Finset.univ :
          Finset κ)) = q),
        cv R M Finset.univ n p' h' (((vectorTransport χ R).f n).hom x) =
          tprod R Φ hp hd (finrank_obstruction L Finset.univ) hq (cv R L Finset.univ n p h x)
            (castTop R hq0 (unitTop R h0)) := by
      intro q hq0 hp hd hq
      subst hq0
      obtain rfl : p = p' := by omega
      rw [cv_vt' R χ n p h h' x]
      have h1 := tprod_unit_right R h0 Φ₀ (ContinuousLinearEquiv.refl ℝ _) (fun e => hΦ₀ e 0)
        (finrank_obstruction M Finset.univ)
        (trwc R (obsEq χ) p (dimE_eq χ) (cv R L Finset.univ n p h x))
      rw [trw_refl R (ContinuousLinearEquiv.refl ℝ _) (fun _ => rfl)] at h1
      rw [← h1]
      exact tprod_dualCast R (obsEq χ) Φ₀ Φ (fun _ _ => rfl) (dimE_eq χ) _ _ hd
        (finrank_obstruction L Finset.univ) (finrank_obstruction M Finset.univ) h0 _ _
    exact key _ (dim_empty M _ hJ) hp hd (finrank_obstruction M _)

theorem isAdded_unique_eq {κ μ : Type} [DecidableEq κ] [Fintype κ] [DecidableEq μ] [Fintype μ]
    {L : GA.Labels.{0, 0} κ} {M : GA.Labels.{0, 0} μ}
    {s : (c : μ) → (vectorMinus R (unitLabels (labelAt M c)) (Finset.univ : Finset Unit)).X 0}
    {r r' : κ → μ} [i1 : Fintype ↥(Set.range r)] [i2 : Fintype ↥(Set.range r')] (hr : r = r')
    {f f' : vectorMinus R L Finset.univ ⟶ vectorMinus R M Finset.univ}
    (hf : IsAdded R L M s r f) (hf' : IsAdded R L M s r' f') : f = f' := by
  subst hr
  obtain rfl := Subsingleton.elim i1 i2
  exact IsAdded.unique R hf hf'

end Vector

/-! ### The action on corner indices -/

section Action

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
  {B : ∀ t : FlowTriple P, Set (Atl.index t)}
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  (e : ∀ t, subB.index t ≃ ↥(B t))

/-- `b` is the image of the corner index `c` under `g`: the position is translated and the base
index is moved by `Ā`'s action. -/
structure Img (g : H) {t t' : FlowTriple P} {v : F.X.Strata t} {w : F.X.Strata t'}
    (c : cornerIndex F.toFlowCategoryDiagram subB.index t v)
    (b : cornerIndex F.toFlowCategoryDiagram subB.index t' w) : Prop where
  slot : TransSlot (fun z p => F.gen.act z g p) c.1.1 b.1.1
  triple : b.1.1.triple = F.gen.triple g c.1.1.triple
  snd : HEq (e _ b.2).val (Atl.barAct g _ (e _ c.2).val)

theorem e_cast {t t' : FlowTriple P} (h : t = t') (a : subB.index t) :
    HEq (e t' (cast (congrArg subB.index h) a)).val (e t a).val := by
  subst h
  rfl

theorem Img.unique {g : H} {t t' : FlowTriple P} {v : F.X.Strata t} {w : F.X.Strata t'}
    {c : cornerIndex F.toFlowCategoryDiagram subB.index t v}
    {b b' : cornerIndex F.toFlowCategoryDiagram subB.index t' w}
    (h : Img Atl e g c b) (h' : Img Atl e g c b') : b = b' := by
  have hx : b.1.1 = b'.1.1 := h.slot.unique h'.slot
  have hs : HEq (e _ b.2).val (e _ b'.2).val := h.snd.trans h'.snd.symm
  obtain ⟨⟨x, hx1⟩, a⟩ := b
  obtain ⟨⟨x', hx2⟩, a'⟩ := b'
  change x = x' at hx
  subst hx
  have : a = a' := (e _).injective (Subtype.ext (eq_of_heq hs))
  subst this
  rfl

theorem Img.one {t : FlowTriple P} {v : F.X.Strata t}
    (c : cornerIndex F.toFlowCategoryDiagram subB.index t v) : Img Atl e 1 c c where
  slot := ⟨rfl, fun k l hkl => by rw [Fin.ext hkl],
    congrArg (Sigma.mk c.1.1.p.1) (F.gen.act_one _ _).symm,
    congrArg (Sigma.mk c.1.1.q.1) (F.gen.act_one _ _).symm⟩
  triple := (F.gen.triple_one _).symm
  snd := (Atl.barAct_one _ _).symm

theorem Img.comp {g h : H} {t t' t'' : FlowTriple P} {v : F.X.Strata t} {w : F.X.Strata t'}
    {x : F.X.Strata t''} {c : cornerIndex F.toFlowCategoryDiagram subB.index t v}
    {b : cornerIndex F.toFlowCategoryDiagram subB.index t' w}
    {d : cornerIndex F.toFlowCategoryDiagram subB.index t'' x}
    (h₁ : Img Atl e h c b) (h₂ : Img Atl e g b d) : Img Atl e (g * h) c d where
  slot := by
    obtain ⟨a1, a2, a3, a4⟩ := h₁.slot
    obtain ⟨b1, b2, b3, b4⟩ := h₂.slot
    refine ⟨b1.trans a1, fun k l hkl => ?_, ?_, ?_⟩
    · have hz : k.val < b.1.1.pos.m + 1 := by have := k.isLt; omega
      exact (b2 k ⟨k.val, hz⟩ rfl).trans (a2 ⟨k.val, hz⟩ l hkl)
    · refine b3.trans ((congrArg (fun w : P.total =>
        (⟨w.1, F.gen.act w.1 g w.2⟩ : P.total)) a3).trans ?_)
      exact congrArg (Sigma.mk c.1.1.p.1) (F.gen.act_mul _ g h _).symm
    · refine b4.trans ((congrArg (fun w : P.total =>
        (⟨w.1, F.gen.act w.1 g w.2⟩ : P.total)) a4).trans ?_)
      exact congrArg (Sigma.mk c.1.1.q.1) (F.gen.act_mul _ g h _).symm
  triple := h₂.triple.trans
    ((congrArg (F.gen.triple g) h₁.triple).trans (F.gen.triple_mul g h _).symm)
  snd := h₂.snd.trans ((barAct_base_congr Atl g h₁.triple h₁.snd).trans
    (Atl.barAct_mul g h _ _).symm)

theorem Img.face {g : H} {T U T' U' : FlowTriple P} (d : FaceDatum T U) (d' : FaceDatum T' U')
    (hk : d'.k.val = d.k.val) {v : F.X.Strata U} {w : F.X.Strata U'}
    {c : cornerIndex F.toFlowCategoryDiagram subB.index U v}
    {b : cornerIndex F.toFlowCategoryDiagram subB.index U' w} (h : Img Atl e g c b) :
    Img Atl e g (faceIdx subB.index d v c) (faceIdx subB.index d' w b) where
  slot := ResolutionPullback.Atlas.TransSlot.ofFace d d' hk h.slot
  triple := (b.1.1.triple_ofFace d').trans
    (h.triple.trans (congrArg (F.gen.triple g) (c.1.1.triple_ofFace d).symm))
  snd := (e_cast Atl e (b.1.1.triple_ofFace d').symm b.2).trans (h.snd.trans
    (barAct_base_congr Atl g (c.1.1.triple_ofFace d).symm
      (e_cast Atl e (c.1.1.triple_ofFace d).symm c.2).symm))

theorem Img.left {g : H} {T U V T' U' V' : FlowTriple P} (d : ProdDatum T U V)
    (d' : ProdDatum T' U' V') {su : F.X.Strata U} {sv : F.X.Strata V} {su' : F.X.Strata U'}
    {sv' : F.X.Strata V'} {c : cornerIndex F.toFlowCategoryDiagram subB.index U su}
    {b : cornerIndex F.toFlowCategoryDiagram subB.index U' su'} (h : Img Atl e g c b) :
    Img Atl e g (prodIdx subB.index d su sv (Sum.inl c))
      (prodIdx subB.index d' su' sv' (Sum.inl b)) where
  slot := ResolutionPullback.Atlas.TransSlot.ofLeft d d' h.slot
  triple := (b.1.1.triple_ofLeft d').trans
    (h.triple.trans (congrArg (F.gen.triple g) (c.1.1.triple_ofLeft d).symm))
  snd := (e_cast Atl e (b.1.1.triple_ofLeft d').symm b.2).trans (h.snd.trans
    (barAct_base_congr Atl g (c.1.1.triple_ofLeft d).symm
      (e_cast Atl e (c.1.1.triple_ofLeft d).symm c.2).symm))

theorem Img.right {g : H} {T U V T' U' V' : FlowTriple P} (d : ProdDatum T U V)
    (d' : ProdDatum T' U' V') (hk : d'.k.val = d.k.val) {su : F.X.Strata U} {sv : F.X.Strata V}
    {su' : F.X.Strata U'} {sv' : F.X.Strata V'}
    {c : cornerIndex F.toFlowCategoryDiagram subB.index V sv}
    {b : cornerIndex F.toFlowCategoryDiagram subB.index V' sv'} (h : Img Atl e g c b) :
    Img Atl e g (prodIdx subB.index d su sv (Sum.inr c))
      (prodIdx subB.index d' su' sv' (Sum.inr b)) where
  slot := ResolutionPullback.Atlas.TransSlot.ofRight d d' hk h.slot
  triple := (b.1.1.triple_ofRight d').trans
    (h.triple.trans (congrArg (F.gen.triple g) (c.1.1.triple_ofRight d).symm))
  snd := (e_cast Atl e (b.1.1.triple_ofRight d').symm b.2).trans (h.snd.trans
    (barAct_base_congr Atl g (c.1.1.triple_ofRight d).symm
      (e_cast Atl e (c.1.1.triple_ofRight d).symm c.2).symm))

variable {R} (data : AugmentationData subB R)
  (hbase : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
    (e _ a').val = Atl.barAct g t (e t a).val →
    data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)

include hbase in
/-- The action preserves the labels and the fixed fundamental cycles. -/
theorem img_label {g : H} {t t' : FlowTriple P} {v : F.X.Strata t} {w : F.X.Strata t'}
    {c : cornerIndex F.toFlowCategoryDiagram subB.index t v}
    {b : cornerIndex F.toFlowCategoryDiagram subB.index t' w} (h : Img Atl e g c b) :
    labelAt (subB.atlas t' w).atlas.lab b = labelAt (subB.atlas t v).atlas.lab c ∧
      HEq (data.seedAt t' w b) (data.seedAt t v c) := by
  have key : ∀ (T : FlowTriple P), T = F.gen.triple g c.1.1.triple → ∀ a' : subB.index T,
      HEq (e T a').val (Atl.barAct g _ (e _ c.2).val) →
      data.baseLabel T a' = data.baseLabel _ c.2 ∧
        HEq (data.seed T a').val (data.seed _ c.2).val := by
    intro T hT a' ha
    subst hT
    exact hbase g _ c.2 a' (eq_of_heq ha)
  obtain ⟨h1, h2⟩ := key _ h.triple b.2 h.snd
  exact ⟨(data.baseLabel_spec _ _ b).trans (h1.trans (data.baseLabel_spec _ _ c).symm),
    (data.seedAt_heq _ _ b).trans (h2.trans (data.seedAt_heq _ _ c).symm)⟩

variable {Atl e data}
  {hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
    (subB.atlas t s).atlas.charts.space I ≃ₜ
      (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s))}

/-- `IsChartAct` in terms of `Img`, at any presentation of the translated triple and stratum. -/
theorem exists_act {g : H} {t : FlowTriple P} {φ : ChartActFamily data g t}
    (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g t φ) (u : F.X.Strata t)
    {t' : FlowTriple P} (ht : F.gen.triple g t = t') (w : F.X.Strata t')
    (hw : HEq (F.strataAct g u) w) :
    ∃ ψ : LabelIso (subB.atlas t u).atlas.lab (subB.atlas t' w).atlas.lab,
      (∀ c, Img Atl e g c (ψ.idx c)) ∧ (∀ a v, HEq (ψ.obs a v) v) ∧
      HEq (obsActApp data φ u)
        (vectorTransport (ψ.fin Finset.univ Finset.univ (fun _ => by simp)) R) := by
  subst ht
  obtain rfl := eq_of_heq hw
  refine ⟨(φ u u le_rfl).toLabelIso, fun c => ?_, fun a v => hφ.obs u u le_rfl a v, HEq.rfl⟩
  have h1 := hφ.idx u u le_rfl c
  have h2 := Atl.lift_spec g t u (Resolution.incIdx e t u c)
  rw [← h1] at h2
  exact ⟨h2.1, ActChart.triple_translate g c.1.1 _ h2.1, h2.2⟩

end Action

/-! ### Reindexing of homotopy colimits -/

section Reindexing

variable {R}

theorem totalMap_reindex_comp {S T U : Type} [PartialOrder S] [Fintype S] [PartialOrder T]
    [Fintype T] [PartialOrder U] [Fintype U] {G₁ : HA.Diagram R S} {G₂ : HA.Diagram R T}
    {G₃ : HA.Diagram R U} (σ : S → T) (hσ : StrictMono σ) (τ : T → U) (hτ : StrictMono τ)
    (α : HA.DiagramHom G₁ (comapDiagram σ hσ G₂)) (β : HA.DiagramHom G₂ (comapDiagram τ hτ G₃)) :
    (HA.totalMap α ≫ reindexTotal σ hσ G₂) ≫ (HA.totalMap β ≫ reindexTotal τ hτ G₃) =
      HA.totalMap (G := comapDiagram (fun s => τ (σ s)) (hτ.comp hσ) G₃)
        (α.comp (comapHom σ hσ β)) ≫ reindexTotal (fun s => τ (σ s)) (hτ.comp hσ) G₃ := by
  rw [Category.assoc, ← Category.assoc (reindexTotal σ hσ G₂), ← reindexTotal_natural,
    Category.assoc, reindexTotal_comp, ← Category.assoc, ← HA.totalMap_comp]

theorem totalMap_reindex_congr {S : Type} [PartialOrder S] [Fintype S] {κ : Type} {X : κ → Type}
    [∀ i, PartialOrder (X i)] [∀ i, Fintype (X i)] (G : ∀ i, HA.Diagram R (X i))
    {G₁ : HA.Diagram R S} {i i' : κ} (hi : i = i') (σ : S → X i) (σ' : S → X i')
    (hσm : StrictMono σ) (hσm' : StrictMono σ') (hσ : ∀ s, HEq (σ s) (σ' s))
    (α : HA.DiagramHom G₁ (comapDiagram σ hσm (G i)))
    (α' : HA.DiagramHom G₁ (comapDiagram σ' hσm' (G i')))
    (hα : ∀ a b h, HEq (α.app a b h) (α'.app a b h)) :
    HEq (HA.totalMap α ≫ reindexTotal σ hσm (G i))
      (HA.totalMap α' ≫ reindexTotal σ' hσm' (G i')) := by
  subst hi
  obtain rfl : σ = σ' := funext fun s => eq_of_heq (hσ s)
  obtain rfl : α = α' := HA.DiagramHom.ext _ _ fun a b h => eq_of_heq (hα a b h)
  rfl

/-- `tensorHom`, typed as a morphism into the pullback along the product map. -/
def tensorHomProd {S₁ S₂ S₁' S₂' : Type} [PartialOrder S₁] [Fintype S₁] [PartialOrder S₂]
    [Fintype S₂] [PartialOrder S₁'] [Fintype S₁'] [PartialOrder S₂'] [Fintype S₂']
    {F₁ : HA.Diagram R S₁} {G₁ : HA.Diagram R S₂} {F₂ : HA.Diagram R S₁'}
    {G₂ : HA.Diagram R S₂'} (σ₁ : S₁ → S₁') (h₁ : StrictMono σ₁) (σ₂ : S₂ → S₂')
    (h₂ : StrictMono σ₂) (hm : StrictMono (Prod.map σ₁ σ₂))
    (α₁ : HA.DiagramHom F₁ (comapDiagram σ₁ h₁ F₂))
    (α₂ : HA.DiagramHom G₁ (comapDiagram σ₂ h₂ G₂)) :
    HA.DiagramHom (F₁.tensor G₁) (comapDiagram (Prod.map σ₁ σ₂) hm (F₂.tensor G₂)) where
  app a b h := HA.tensorMap (α₁.app a.1 b.1 h.1) (α₂.app a.2 b.2 h.2)
  naturality h i l r := (tensorHom α₁ α₂).naturality h i l r

theorem prod_square {S₁ S₂ T S₁' S₂' T' : Type} [PartialOrder S₁] [Fintype S₁]
    [PartialOrder S₂] [Fintype S₂] [PartialOrder T] [Fintype T] [PartialOrder S₁'] [Fintype S₁']
    [PartialOrder S₂'] [Fintype S₂'] [PartialOrder T'] [Fintype T']
    {F₁ : HA.Diagram R S₁} {G₁ : HA.Diagram R S₂} {K₁ : HA.Diagram R T}
    {F₂ : HA.Diagram R S₁'} {G₂ : HA.Diagram R S₂'} {K₂ : HA.Diagram R T'}
    (σ₁ : S₁ → S₁') (h₁ : StrictMono σ₁) (σ₂ : S₂ → S₂') (h₂ : StrictMono σ₂)
    (τ : T → T') (hτ : StrictMono τ) (Q : S₁ × S₂ → T) (hQ : StrictMono Q)
    (Q' : S₁' × S₂' → T') (hQ' : StrictMono Q')
    (α₁ : HA.DiagramHom F₁ (comapDiagram σ₁ h₁ F₂))
    (α₂ : HA.DiagramHom G₁ (comapDiagram σ₂ h₂ G₂))
    (β : HA.DiagramHom K₁ (comapDiagram τ hτ K₂))
    (m : HA.DiagramHom (F₁.tensor G₁) (comapDiagram Q hQ K₁))
    (m' : HA.DiagramHom (F₂.tensor G₂) (comapDiagram Q' hQ' K₂))
    (z : HA.EZCommutes F₁ G₁) (z' : HA.EZCommutes F₂ G₂)
    (hσ : ∀ x, τ (Q x) = Q' (σ₁ x.1, σ₂ x.2))
    (hm : ∀ a b h, HEq (m.app a b h ≫ β.app (Q a) (Q b) (hQ.monotone h))
      (HA.tensorMap (α₁.app a.1 b.1 h.1) (α₂.app a.2 b.2 h.2) ≫
        m'.app (σ₁ a.1, σ₂ a.2) (σ₁ b.1, σ₂ b.2) ⟨h₁.monotone h.1, h₂.monotone h.2⟩)) :
    (HA.ezArrow z ≫ HA.totalMap m ≫ reindexTotal Q hQ K₁) ≫
        (HA.totalMap β ≫ reindexTotal τ hτ K₂) =
      HA.tensorMap (HA.totalMap α₁ ≫ reindexTotal σ₁ h₁ F₂)
          (HA.totalMap α₂ ≫ reindexTotal σ₂ h₂ G₂) ≫
        HA.ezArrow z' ≫ HA.totalMap m' ≫ reindexTotal Q' hQ' K₂ := by
  have hm' : StrictMono (Prod.map σ₁ σ₂) := by
    intro x y hxy
    rcases Prod.lt_iff.1 hxy with ⟨k₁, k₂⟩ | ⟨k₁, k₂⟩
    · exact Prod.lt_iff.2 (Or.inl ⟨h₁ k₁, h₂.monotone k₂⟩)
    · exact Prod.lt_iff.2 (Or.inr ⟨h₁.monotone k₁, h₂ k₂⟩)
  have hz : HA.EZCommutes (comapDiagram σ₁ h₁ F₂) (comapDiagram σ₂ h₂ G₂) :=
    ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R _ _ _ _
  let t := tensorHomProd σ₁ h₁ σ₂ h₂ hm' α₁ α₂
  have e1 : HA.tensorMap (HA.totalMap α₁ ≫ reindexTotal σ₁ h₁ F₂)
        (HA.totalMap α₂ ≫ reindexTotal σ₂ h₂ G₂) ≫ HA.ezArrow z' =
      HA.ezArrow z ≫ (HA.totalMap t ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂)) := by
    have a1 := ezArrow_reindex σ₁ h₁ σ₂ h₂ F₂ G₂ z' hz hm'
    have a2 := ezArrow_natural α₁ α₂ z hz
    have a3 : HA.totalMap (tensorHom α₁ α₂) ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂) =
        HA.totalMap t ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂) := rfl
    rw [HA.tensorMap_comp]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (HA.tensorMap (HA.totalMap α₁) (HA.totalMap α₂) ≫ ·) a1).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂)) a2).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (HA.ezArrow z ≫ ·) a3
  have e2 := totalMap_reindex_comp Q hQ τ hτ m β
  have e3 := totalMap_reindex_comp (Prod.map σ₁ σ₂) hm' Q' hQ' (G₁ := F₁.tensor G₁)
    (G₂ := F₂.tensor G₂) t m'
  have e4 : HA.totalMap (G := comapDiagram (fun s => τ (Q s)) (hτ.comp hQ) K₂)
          (m.comp (comapHom Q hQ β)) ≫ reindexTotal (fun s => τ (Q s)) (hτ.comp hQ) K₂ =
        HA.totalMap (G := comapDiagram (fun s => Q' (Prod.map σ₁ σ₂ s)) (hQ'.comp hm') K₂)
          (t.comp (comapHom (Prod.map σ₁ σ₂) hm' m')) ≫
          reindexTotal (fun s => Q' (Prod.map σ₁ σ₂ s)) (hQ'.comp hm') K₂ :=
    eq_of_heq (totalMap_reindex_congr (G := fun _ : Unit => K₂) (i := ()) (i' := ()) rfl
      _ _ _ _ (fun x => heq_of_eq (hσ x)) _ _ hm)
  have e5 := e2.trans (e4.trans e3.symm)
  calc (HA.ezArrow z ≫ HA.totalMap m ≫ reindexTotal Q hQ K₁) ≫
        (HA.totalMap β ≫ reindexTotal τ hτ K₂)
      = HA.ezArrow z ≫ ((HA.totalMap m ≫ reindexTotal Q hQ K₁) ≫
          (HA.totalMap β ≫ reindexTotal τ hτ K₂)) := Category.assoc _ _ _
    _ = HA.ezArrow z ≫ ((HA.totalMap t ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂)) ≫
          (HA.totalMap m' ≫ reindexTotal Q' hQ' K₂)) := congrArg (HA.ezArrow z ≫ ·) e5
    _ = (HA.ezArrow z ≫ (HA.totalMap t ≫ reindexTotal (Prod.map σ₁ σ₂) hm' (F₂.tensor G₂))) ≫
          (HA.totalMap m' ≫ reindexTotal Q' hQ' K₂) := (Category.assoc _ _ _).symm
    _ = (HA.tensorMap (HA.totalMap α₁ ≫ reindexTotal σ₁ h₁ F₂)
            (HA.totalMap α₂ ≫ reindexTotal σ₂ h₂ G₂) ≫ HA.ezArrow z') ≫
          (HA.totalMap m' ≫ reindexTotal Q' hQ' K₂) :=
        congrArg (· ≫ (HA.totalMap m' ≫ reindexTotal Q' hQ' K₂)) e1.symm
    _ = _ := Category.assoc _ _ _

end Reindexing

/-! ### Product maps -/

section Prod

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R} {T X Y : FlowTriple P} {d : ProdDatum T X Y}

theorem prod_lab (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    (pin.atlas (le_refl u) (le_refl v)).lab =
      productLabels (A.atlas X u).atlas.lab (A.atlas Y v).atlas.lab :=
  (pin.isProduct (le_refl u) (le_refl v)).1

/-- The labels of the first factor in the product atlas. -/
def chiL (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    FinIso (A.atlas X u).atlas.lab Finset.univ
      ((pin.atlas (le_refl u) (le_refl v)).lab.restrict (Set.range Sum.inl)) Finset.univ :=
  finIsoOfLabels (M := (pin.atlas (le_refl u) (le_refl v)).lab.restrict (Set.range Sum.inl))
    (univInlEquiv _ _) (fun a => by
      rw [show (pin.atlas (le_refl u) (le_refl v)).lab = _ from
        (pin.isProduct (le_refl u) (le_refl v)).1]
      rfl)

/-- The labels of the second factor in the product atlas. -/
def chiR (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    FinIso (A.atlas Y v).atlas.lab Finset.univ (pin.atlas (le_refl u) (le_refl v)).lab
      (Finset.univ \ GA.upSet (Set.range (Sum.inl : cornerIndex D A.index X u →
        cornerIndex D A.index X u ⊕ cornerIndex D A.index Y v)) Finset.univ) :=
  finIsoOfLabels (M := (pin.atlas (le_refl u) (le_refl v)).lab)
    (univInrEquiv _ _) (fun b => by
      rw [show (pin.atlas (le_refl u) (le_refl v)).lab = _ from
        (pin.isProduct (le_refl u) (le_refl v)).1]
      rfl)

/-- The cross product in the product atlas. -/
def prodQ (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    HA.tensorCx (vectorMinus R (A.atlas X u).atlas.lab Finset.univ)
        (vectorMinus R (A.atlas Y v).atlas.lab Finset.univ) ⟶
      vectorMinus R (pin.atlas (le_refl u) (le_refl v)).lab Finset.univ :=
  HA.tensorMap (vectorTransport (chiL pin u v) R) (vectorTransport (chiR pin u v) R) ≫
    vectorProduct R (pin.atlas (le_refl u) (le_refl v)).lab (Set.range Sum.inl)

/-- The identification with the atlas of `T` and multiplication by the new cycle. -/
def prodW (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    vectorMinus R (pin.atlas (le_refl u) (le_refl v)).lab Finset.univ ⟶
      vectorMinus R (A.atlas T (prodStratum D.X d u v)).atlas.lab Finset.univ :=
  vectorTransport ((pin.ident (le_refl u) (le_refl v)).toLabelIso.fin Finset.univ Finset.univ
    (fun _ => by simp)) R ≫
    tensorCycle _ _ (pin.cycle u v).val (pin.cycle u v).closed ≫
    vectorProduct R (A.atlas T (prodStratum D.X d u v)).atlas.lab
      (Set.range (prodIdx A.index d u v))

theorem obsProdApp_eq (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    obsProdApp data pin u v = prodQ pin u v ≫ prodW pin u v := by
  unfold obsProdApp prodQ prodW ProductInput.obsSign obsProdSignValue
  rw [Units.val_one, one_smul, Category.assoc]
  rfl

theorem isAdded_prodW (pin : ProductInput data d) (u : D.X.Strata X) (v : D.X.Strata Y) :
    IsAdded R (pin.atlas (le_refl u) (le_refl v)).lab
      (A.atlas T (prodStratum D.X d u v)).atlas.lab
      (data.seedAt T (prodStratum D.X d u v)) (prodIdx A.index d u v) (prodW pin u v) := by
  set ι := (pin.ident (le_refl u) (le_refl v)).toLabelIso.fin Finset.univ Finset.univ
    (fun _ => by simp) with hι
  let Φ := (prodEq (obsEq ι) (ContinuousLinearEquiv.refl ℝ
    (GA.E (A.atlas T (prodStratum D.X d u v)).atlas.lab
      (Finset.univ \ GA.upSet (Set.range (prodIdx A.index d u v)) Finset.univ)))).trans
    (adjoinEquiv (A.atlas T (prodStratum D.X d u v)).atlas.lab (Set.range (prodIdx A.index d u v)))
  refine ⟨Φ, fun x g c => ?_, fun x g a m => ?_, ?_⟩
  · have h1 : Φ (x, g) ⟨prodIdx A.index d u v c, Finset.mem_univ _⟩ =
        obsEq ι x ⟨⟨prodIdx A.index d u v c, ⟨c, rfl⟩⟩, Finset.mem_univ _⟩ :=
      Adjoin.vec_in (Set.range (prodIdx A.index d u v))
        (A.atlas T (prodStratum D.X d u v)).atlas.lab (obsEq ι x) g
        ⟨prodIdx A.index d u v c, Finset.mem_univ _⟩ ⟨c, rfl⟩
    have h2 : (⟨⟨prodIdx A.index d u v c, ⟨c, rfl⟩⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Set.range (prodIdx A.index d u v)))) =
        ι.idx ⟨c, Finset.mem_univ _⟩ :=
      Subtype.ext (Subtype.ext (pin.ident_idx (le_refl u) (le_refl v) c).symm)
    have h3 : HEq (obsEq ι x ⟨⟨prodIdx A.index d u v c, ⟨c, rfl⟩⟩, Finset.mem_univ _⟩)
        (obsEq ι x (ι.idx ⟨c, Finset.mem_univ _⟩)) := by rw [h2]
    rw [h1]
    refine h3.trans ((heq_of_eq (obsEq_apply ι x _)).trans ?_)
    exact pin.ident_obs (le_refl u) (le_refl v) c _
  · exact Adjoin.vec_out (Set.range (prodIdx A.index d u v))
      (A.atlas T (prodStratum D.X d u v)).atlas.lab (obsEq ι x) g ⟨a, Finset.mem_univ _⟩
      ((mem_compl_up _ a).1 m)
  · exact IsExt.precomp_transport R ι
      (isExt_product R (A.atlas T (prodStratum D.X d u v)).atlas.lab
        (Set.range (prodIdx A.index d u v)) (pin.cycle u v).val (pin.cycle u v).closed)
      Φ (fun _ _ => rfl)

theorem finIsoOfLabels_obs {ι κ : Type} {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    {I : Finset ι} {K : Finset κ} (idx : I ≃ K)
    (h : ∀ a : I, labelAt L a.val = labelAt M (idx a).val) (a : I) (v : L.E a.val) :
    HEq ((finIsoOfLabels idx h).obs a v) v :=
  heq_indexLabel_iso (h a) v

theorem exists_sum {ι ι' κ κ' : Type} [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ]
    [DecidableEq κ'] {L₁ : GA.Labels.{0, 0} ι} {L₂ : GA.Labels.{0, 0} κ}
    {M₁ : GA.Labels.{0, 0} ι'} {M₂ : GA.Labels.{0, 0} κ'} {N : GA.Labels.{0, 0} (ι ⊕ κ)}
    {N' : GA.Labels.{0, 0} (ι' ⊕ κ')} (hN : N = productLabels L₁ L₂)
    (hN' : N' = productLabels M₁ M₂) (ψ₁ : LabelIso L₁ M₁) (ψ₂ : LabelIso L₂ M₂)
    (o₁ : ∀ a v, HEq (ψ₁.obs a v) v) (o₂ : ∀ a v, HEq (ψ₂.obs a v) v) :
    ∃ β : LabelIso N N', (∀ c, β.idx c = Sum.map ψ₁.idx ψ₂.idx c) ∧
      (∀ c v, HEq (β.obs c v) v) := by
  subst hN hN'
  refine ⟨{ idx := Equiv.sumCongr ψ₁.idx ψ₂.idx
            gam := fun c => Sum.rec (motive := fun c => (productLabels L₁ L₂).Γ c ≃*
              (productLabels M₁ M₂).Γ (Equiv.sumCongr ψ₁.idx ψ₂.idx c))
              (fun a => ψ₁.gam a) (fun b => ψ₂.gam b) c
            obs := fun c => Sum.rec (motive := fun c => (productLabels L₁ L₂).E c ≃L[ℝ]
              (productLabels M₁ M₂).E (Equiv.sumCongr ψ₁.idx ψ₂.idx c))
              (fun a => ψ₁.obs a) (fun b => ψ₂.obs b) c
            obs_act := fun c => by
              cases c with
              | inl a => exact ψ₁.obs_act a
              | inr b => exact ψ₂.obs_act b },
    fun c => by cases c <;> rfl, fun c => ?_⟩
  cases c with
  | inl a => exact o₁ a
  | inr b => exact o₂ b

end Prod

/-! ### The five laws -/

section Laws

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} {Atl : EquivariantCornerAtlas F}
  {B : ∀ t : FlowTriple P, Set (Atl.index t)}
  {subB : CornerAtlas F.toFlowCategoryDiagram} [∀ t, Finite (subB.index t)]
  {e : ∀ t, subB.index t ≃ ↥(B t)}
  {hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
    (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
    (subB.atlas t s).atlas.charts.space I ≃ₜ
      (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s))}
  {R : Type} [CommRing R] {data : AugmentationData subB R}

/-- The components `obsActApp` as a morphism of diagrams. -/
def actHom {g : H} {t : FlowTriple P} (oc : ∀ t, ObsCoherent data t)
    (φ : ChartActFamily data g t) (nat : ObsActNatural data φ) :
    HA.DiagramHom (obsDiag (oc t))
      (comapDiagram (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g t)
        (obsDiag (oc (F.gen.triple g t)))) where
  app _ b _ := obsActApp data φ b
  naturality _ _ _ r := nat _ _ r

theorem obsActOf_eq {g : H} {t : FlowTriple P} (oc : ∀ t, ObsCoherent data t)
    (φ : ChartActFamily data g t) (nat : ObsActNatural data φ) :
    obsActOf Atl data oc φ nat =
      HA.totalMap (actHom (Atl := Atl) oc φ nat) ≫
        reindexTotal (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g t)
          (obsDiag (oc (F.gen.triple g t))) := rfl

variable
  (hbase : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
    (e _ a').val = Atl.barAct g t (e t a).val →
    data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)

include hbase in
theorem act_natural {g : H} {t : FlowTriple P} {φ : ChartActFamily data g t}
    (hφ : IsChartAct Atl (Resolution.incIdx e) hc data g t φ) : ObsActNatural data φ := by
  intro u' u h
  obtain ⟨ψ, h₁, o₁, e₁⟩ := exists_act hφ u rfl (F.strataAct g u) HEq.rfl
  obtain ⟨ψ', h₂, o₂, e₂⟩ := exists_act hφ u' rfl (F.strataAct g u') HEq.rfl
  rw [eq_of_heq e₁, eq_of_heq e₂]
  have L := IsAdded.comp R (r₂ := ψ'.idx) ψ'.idx.injective
    (fun c => (img_label Atl e data hbase (h₂ c)).1)
    (fun c => (img_label Atl e data hbase (h₂ c)).2) (isAdded_restr data t h)
    (isAdded_vt R (data.seedAt _ _) ψ' o₂)
  have Rr := IsAdded.comp R
    (r₂ := restrIdx subB.index (F.strataAct_mono g h))
    (restrIdx_injective _ _) (restr_label data _ _) (restr_seed data _ _)
    (isAdded_vt R (data.seedAt _ _) ψ o₁)
    (isAdded_restr data (F.gen.triple g t) (F.strataAct_mono g h))
  refine isAdded_unique_eq R (funext fun c => ?_) L Rr
  have k : Img Atl e g (restrIdx subB.index h c)
      (restrIdx subB.index (F.strataAct_mono g h) (ψ.idx c)) :=
    ⟨(h₁ c).slot, (h₁ c).triple, (h₁ c).snd⟩
  exact Img.unique Atl e (h₂ _) k

theorem act_unit (oc : ∀ t, ObsCoherent data t) {t : FlowTriple P}
    (φ : ChartActFamily data 1 t) (hφ : IsChartAct Atl (Resolution.incIdx e) hc data 1 t φ)
    (n : ObsActNatural data φ) :
    HEq (obsActOf Atl data oc φ n) (𝟙 (augObs (oc t))) := by
  have hσ : ∀ u : F.X.Strata t, HEq (F.strataAct 1 u) u := fun u => by
    rw [F.strataAct_one]
    exact cast_heq _ _
  have key := totalMap_reindex_congr (G := fun T => obsDiag (oc T)) (F.gen.triple_one t)
    (F.strataAct 1) (fun u => u) (ResolutionPinning.strataAct_strictMono Atl 1 t)
    (fun _ _ h => h) hσ (actHom (Atl := Atl) oc φ n) (HA.DiagramHom.id (obsDiag (oc t)))
    (fun a b k => by
      change HEq (obsActApp data φ b) (𝟙 (vectorMinus R (subB.atlas t b).atlas.lab Finset.univ))
      obtain ⟨ψ, h₁, o₁, e₁⟩ := exists_act hφ b (F.gen.triple_one t) b (hσ b)
      refine e₁.trans (heq_of_eq ?_)
      have hidx : ∀ c, ψ.idx c = c := fun c => Img.unique Atl e (h₁ c) (Img.one Atl e c)
      have i₁ := isAdded_vt R (data.seedAt t b) ψ o₁
      have i₂ := isAdded_restr data t (le_refl b)
      rw [← obsMap_self data t b]
      exact isAdded_unique_eq R (funext fun c => hidx c) i₁ i₂)
  refine (heq_of_eq (obsActOf_eq (Atl := Atl) oc φ n)).trans (key.trans (heq_of_eq ?_))
  change HA.totalMap (HA.DiagramHom.id (obsDiag (oc t))) ≫
    reindexTotal (fun s => s) _ (obsDiag (oc t)) = 𝟙 _
  rw [HA.totalMap_id, reindexTotal_id]
  exact Category.id_comp _

include hbase in
theorem act_mul (oc : ∀ t, ObsCoherent data t) {g h : H} {t : FlowTriple P}
    (φ₁ : ChartActFamily data h t)
    (hφ₁ : IsChartAct Atl (Resolution.incIdx e) hc data h t φ₁)
    (φ₂ : ChartActFamily data g (F.gen.triple h t))
    (hφ₂ : IsChartAct Atl (Resolution.incIdx e) hc data g (F.gen.triple h t) φ₂)
    (φ₃ : ChartActFamily data (g * h) t)
    (hφ₃ : IsChartAct Atl (Resolution.incIdx e) hc data (g * h) t φ₃)
    (n₁ : ObsActNatural data φ₁) (n₂ : ObsActNatural data φ₂) (n₃ : ObsActNatural data φ₃) :
    HEq (obsActOf Atl data oc φ₃ n₃) (obsActOf Atl data oc φ₁ n₁ ≫ obsActOf Atl data oc φ₂ n₂) := by
  have hσ : ∀ u : F.X.Strata t,
      HEq (F.strataAct (g * h) u) (F.strataAct g (F.strataAct h u)) := fun u => by
    rw [F.strataAct_mul]
    exact cast_heq _ _
  rw [obsActOf_eq (Atl := Atl) oc φ₃, obsActOf_eq (Atl := Atl) oc φ₁,
    obsActOf_eq (Atl := Atl) oc φ₂]
  erw [totalMap_reindex_comp]
  refine totalMap_reindex_congr (G := fun T => obsDiag (oc T)) (F.gen.triple_mul g h t) _ _ _ _
    hσ _ _ fun a b k => ?_
  change HEq (obsActApp data φ₃ b)
    (obsActApp data φ₁ b ≫ obsActApp data φ₂ (F.strataAct h b))
  obtain ⟨ψ₁, h₁, o₁, e₁⟩ := exists_act hφ₁ b rfl (F.strataAct h b) HEq.rfl
  obtain ⟨ψ₂, h₂, o₂, e₂⟩ :=
    exists_act hφ₂ (F.strataAct h b) rfl (F.strataAct g (F.strataAct h b)) HEq.rfl
  obtain ⟨ψ₃, h₃, o₃, e₃⟩ :=
    exists_act hφ₃ b (F.gen.triple_mul g h t) (F.strataAct g (F.strataAct h b)) (hσ b)
  rw [eq_of_heq e₁, eq_of_heq e₂]
  refine e₃.trans (heq_of_eq ?_)
  have L := IsAdded.comp R (r₂ := ψ₂.idx) ψ₂.idx.injective
    (fun c => (img_label Atl e data hbase (h₂ c)).1)
    (fun c => (img_label Atl e data hbase (h₂ c)).2)
    (isAdded_vt R (data.seedAt _ _) ψ₁ o₁) (isAdded_vt R (data.seedAt _ _) ψ₂ o₂)
  exact isAdded_unique_eq R
    (funext fun c => Img.unique Atl e (h₃ c) (Img.comp Atl e (h₁ c) (h₂ _)))
    (isAdded_vt R (data.seedAt _ _) ψ₃ o₃) L

include hbase in
theorem act_face (oc : ∀ t, ObsCoherent data t) {g : H} {T U : FlowTriple P}
    (d : FaceDatum T U) (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U))
    (hk : d'.k.val = d.k.val) (f : ObsFaceCoherent data d) (f' : ObsFaceCoherent data d')
    (φT : ChartActFamily data g T)
    (hφT : IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
    (φU : ChartActFamily data g U)
    (hφU : IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
    (nT : ObsActNatural data φT) (nU : ObsActNatural data φU) :
    obsFace f (oc U) (oc T) ≫ obsActOf Atl data oc φT nT =
      obsActOf Atl data oc φU nU ≫
        obsFace f' (oc (F.gen.triple g U)) (oc (F.gen.triple g T)) := by
  have hσ : ∀ u : F.X.Strata U,
      F.strataAct g (faceStratum F.X d u) = faceStratum F.X d' (F.strataAct g u) := fun u =>
    translate_faceStratum (W := F.X) (act := fun z p => F.gen.act z g p) d d' hk
      (fun s => F.strataAct g s) (fun s => F.strataAct g s)
      (fun s => Atl.strataAct_translate g _ s) (fun s => Atl.strataAct_translate g _ s) u
  change (HA.totalMap (obsFaceHom f (oc U) (oc T)) ≫
        reindexTotal (faceStratum F.X d) (faceStratum_strictMono d) (obsDiag (oc T))) ≫
      (HA.totalMap (actHom (Atl := Atl) oc φT nT) ≫
        reindexTotal (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g T)
          (obsDiag (oc (F.gen.triple g T)))) =
    (HA.totalMap (actHom (Atl := Atl) oc φU nU) ≫
        reindexTotal (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g U)
          (obsDiag (oc (F.gen.triple g U)))) ≫
      (HA.totalMap (obsFaceHom f' (oc (F.gen.triple g U)) (oc (F.gen.triple g T))) ≫
        reindexTotal (faceStratum F.X d') (faceStratum_strictMono d')
          (obsDiag (oc (F.gen.triple g T))))
  erw [totalMap_reindex_comp, totalMap_reindex_comp]
  refine eq_of_heq (totalMap_reindex_congr (G := fun T => obsDiag (oc T)) rfl _ _ _ _
    (fun u => heq_of_eq (hσ u)) _ _ fun a b k => ?_)
  change HEq (obsFaceApp data d b ≫ obsActApp data φT (faceStratum F.X d b))
    (obsActApp data φU b ≫ obsFaceApp data d' (F.strataAct g b))
  obtain ⟨ψU, hU, oU, eU⟩ := exists_act hφU b rfl (F.strataAct g b) HEq.rfl
  obtain ⟨ψT, hT, oT, eT⟩ := exists_act hφT (faceStratum F.X d b) rfl
    (faceStratum F.X d' (F.strataAct g b)) (heq_of_eq (hσ b))
  rw [eq_of_heq eU]
  refine (heq_comp rfl rfl (by rw [hσ]) HEq.rfl eT).trans (heq_of_eq ?_)
  have L := IsAdded.comp R (r₂ := ψT.idx) ψT.idx.injective
    (fun c => (img_label Atl e data hbase (hT c)).1)
    (fun c => (img_label Atl e data hbase (hT c)).2) (isAdded_face data d b)
    (isAdded_vt R (data.seedAt _ _) ψT oT)
  have Rr := IsAdded.comp R
    (r₂ := faceIdx subB.index d' (F.strataAct g b))
    (data.ident.face_isRestriction d' _).1 (face_label data d' _) (face_seed data d' _)
    (isAdded_vt R (data.seedAt _ _) ψU oU) (isAdded_face data d' (F.strataAct g b))
  exact isAdded_unique_eq R
    (funext fun c => Img.unique Atl e (hT _) (Img.face Atl e d d' hk (hU c))) L Rr

include hbase in
/-- The action commutes with the product in one term of the obstruction diagrams. -/
theorem act_prodApp {g : H} {T U V T' U' V' : FlowTriple P} {d : ProdDatum T U V}
    {d' : ProdDatum T' U' V'} (hk : d'.k.val = d.k.val) (pin : ProductInput data d)
    (pin' : ProductInput data d') {u : F.X.Strata U} {v : F.X.Strata V} {u' : F.X.Strata U'}
    {v' : F.X.Strata V'}
    (ψU : LabelIso (subB.atlas U u).atlas.lab (subB.atlas U' u').atlas.lab)
    (hU : ∀ c, Img Atl e g c (ψU.idx c)) (oU : ∀ a w, HEq (ψU.obs a w) w)
    (ψV : LabelIso (subB.atlas V v).atlas.lab (subB.atlas V' v').atlas.lab)
    (hV : ∀ c, Img Atl e g c (ψV.idx c)) (oV : ∀ a w, HEq (ψV.obs a w) w)
    (ψT : LabelIso (subB.atlas T (prodStratum F.X d u v)).atlas.lab
      (subB.atlas T' (prodStratum F.X d' u' v')).atlas.lab)
    (hT : ∀ c, Img Atl e g c (ψT.idx c)) (oT : ∀ a w, HEq (ψT.obs a w) w) :
    obsProdApp data pin u v ≫
        vectorTransport (ψT.fin Finset.univ Finset.univ (fun _ => by simp)) R =
      HA.tensorMap (vectorTransport (ψU.fin Finset.univ Finset.univ (fun _ => by simp)) R)
          (vectorTransport (ψV.fin Finset.univ Finset.univ (fun _ => by simp)) R) ≫
        obsProdApp data pin' u' v' := by
  obtain ⟨β, hβ, oβ⟩ := exists_sum (prod_lab pin u v) (prod_lab pin' u' v') ψU ψV oU oV
  have hS : ∀ a, a ∈ Set.range (Sum.inl : cornerIndex F.toFlowCategoryDiagram subB.index U u →
        _ ⊕ cornerIndex F.toFlowCategoryDiagram subB.index V v) ↔
      β.idx a ∈ Set.range (Sum.inl : cornerIndex F.toFlowCategoryDiagram subB.index U' u' →
        _ ⊕ cornerIndex F.toFlowCategoryDiagram subB.index V' v') := fun a => by
    rw [hβ]
    cases a <;> simp
  set α : FinIso ((pin.atlas (le_refl u) (le_refl v)).lab.restrict (Set.range Sum.inl))
      Finset.univ ((pin'.atlas (le_refl u') (le_refl v')).lab.restrict (Set.range Sum.inl))
      Finset.univ :=
    { idx := memEquiv (Equiv.subtypeEquiv β.idx hS) Finset.univ Finset.univ (fun _ => by simp)
      gam := fun a => β.gam a.val.val
      obs := fun a => β.obs a.val.val
      obs_act := fun a => β.obs_act a.val.val } with hα
  set γ := β.fin
    (Finset.univ \ GA.upSet (Set.range (Sum.inl :
      cornerIndex F.toFlowCategoryDiagram subB.index U u →
        _ ⊕ cornerIndex F.toFlowCategoryDiagram subB.index V v)) Finset.univ)
    (Finset.univ \ GA.upSet (Set.range (Sum.inl :
      cornerIndex F.toFlowCategoryDiagram subB.index U' u' →
        _ ⊕ cornerIndex F.toFlowCategoryDiagram subB.index V' v')) Finset.univ)
    (fun a => by rw [mem_compl_up, mem_compl_up]; exact not_congr (hS a)) with hγ
  have hco : ∀ x w, adjoinEquiv (pin'.atlas (le_refl u') (le_refl v')).lab (Set.range Sum.inl)
        (obsEq α x, obsEq γ w) =
      obsEq (β.fin Finset.univ Finset.univ (fun _ => by simp))
        (adjoinEquiv (pin.atlas (le_refl u) (le_refl v)).lab (Set.range Sum.inl) (x, w)) := by
    intro x w
    funext ⟨c, hcm⟩
    obtain ⟨a, rfl⟩ := β.idx.surjective c
    have r : obsEq (β.fin Finset.univ Finset.univ (fun _ => by simp))
          (adjoinEquiv (pin.atlas (le_refl u) (le_refl v)).lab (Set.range Sum.inl) (x, w))
          ⟨β.idx a, hcm⟩ =
        β.obs a (adjoinEquiv (pin.atlas (le_refl u) (le_refl v)).lab (Set.range Sum.inl) (x, w)
          ⟨a, Finset.mem_univ _⟩) :=
      obsEq_apply (β.fin Finset.univ Finset.univ (fun _ => by simp)) _ ⟨a, Finset.mem_univ _⟩
    rw [r]
    by_cases ha : a ∈ Set.range (Sum.inl : cornerIndex F.toFlowCategoryDiagram subB.index U u →
        _ ⊕ cornerIndex F.toFlowCategoryDiagram subB.index V v)
    · have l₁ := Adjoin.vec_in (Set.range Sum.inl) (pin'.atlas (le_refl u') (le_refl v')).lab
        (obsEq α x) (obsEq γ w) ⟨β.idx a, Finset.mem_univ _⟩ ((hS a).1 ha)
      have l₂ := Adjoin.vec_in (Set.range Sum.inl) (pin.atlas (le_refl u) (le_refl v)).lab
        x w ⟨a, Finset.mem_univ _⟩ ha
      refine l₁.trans (Eq.trans ?_ (congrArg (β.obs a) l₂).symm)
      exact obsEq_apply α x ⟨⟨a, ha⟩, Finset.mem_univ _⟩
    · have l₁ := Adjoin.vec_out (Set.range Sum.inl) (pin'.atlas (le_refl u') (le_refl v')).lab
        (obsEq α x) (obsEq γ w) ⟨β.idx a, Finset.mem_univ _⟩ (fun h => ha ((hS a).2 h))
      have l₂ := Adjoin.vec_out (Set.range Sum.inl) (pin.atlas (le_refl u) (le_refl v)).lab
        x w ⟨a, Finset.mem_univ _⟩ ha
      refine l₁.trans (Eq.trans ?_ (congrArg (β.obs a) l₂).symm)
      exact obsEq_apply γ w ⟨a, (mem_compl_up _ a).2 ha⟩
  have s₁ : vectorTransport (ψU.fin Finset.univ Finset.univ (fun _ => by simp)) R ≫
        vectorTransport (chiL pin' u' v') R =
      vectorTransport (chiL pin u v) R ≫ vectorTransport α R := by
    refine vt_square R _ _ _ _ fun x => ?_
    funext c
    obtain ⟨a, rfl⟩ := ((ψU.fin Finset.univ Finset.univ (fun _ => by simp)).idx.trans
      (chiL pin' u' v').idx).surjective c
    have e₀ : (chiL pin' u' v').idx
          ((ψU.fin Finset.univ Finset.univ (fun _ => by simp)).idx a) =
        α.idx ((chiL pin u v).idx a) := by
      apply Subtype.ext
      apply Subtype.ext
      change Sum.inl (ψU.idx a.val) = β.idx (Sum.inl a.val)
      rw [hβ]
      rfl
    have l : HEq (obsEq (chiL pin' u' v')
          (obsEq (ψU.fin Finset.univ Finset.univ (fun _ => by simp)) x)
          ((chiL pin' u' v').idx
            ((ψU.fin Finset.univ Finset.univ (fun _ => by simp)).idx a))) (x a) := by
      rw [obsEq_apply, obsEq_apply]
      exact (finIsoOfLabels_obs _ _ _ _).trans (oU a.val (x a))
    have r : HEq (obsEq α (obsEq (chiL pin u v) x) (α.idx ((chiL pin u v).idx a))) (x a) := by
      rw [obsEq_apply, obsEq_apply]
      exact (oβ _ _).trans (finIsoOfLabels_obs _ _ _ _)
    change obsEq (chiL pin' u' v')
        (obsEq (ψU.fin Finset.univ Finset.univ (fun _ => by simp)) x)
        ((chiL pin' u' v').idx ((ψU.fin Finset.univ Finset.univ (fun _ => by simp)).idx a)) =
      obsEq α (obsEq (chiL pin u v) x)
        ((chiL pin' u' v').idx ((ψU.fin Finset.univ Finset.univ (fun _ => by simp)).idx a))
    rw [e₀] at l ⊢
    exact eq_of_heq (l.trans r.symm)
  have s₂ : vectorTransport (ψV.fin Finset.univ Finset.univ (fun _ => by simp)) R ≫
        vectorTransport (chiR pin' u' v') R =
      vectorTransport (chiR pin u v) R ≫ vectorTransport γ R := by
    refine vt_square R _ _ _ _ fun x => ?_
    funext c
    obtain ⟨a, rfl⟩ := ((ψV.fin Finset.univ Finset.univ (fun _ => by simp)).idx.trans
      (chiR pin' u' v').idx).surjective c
    have e₀ : (chiR pin' u' v').idx
          ((ψV.fin Finset.univ Finset.univ (fun _ => by simp)).idx a) =
        γ.idx ((chiR pin u v).idx a) := by
      apply Subtype.ext
      change Sum.inr (ψV.idx a.val) = β.idx (Sum.inr a.val)
      rw [hβ]
      rfl
    have l : HEq (obsEq (chiR pin' u' v')
          (obsEq (ψV.fin Finset.univ Finset.univ (fun _ => by simp)) x)
          ((chiR pin' u' v').idx
            ((ψV.fin Finset.univ Finset.univ (fun _ => by simp)).idx a))) (x a) := by
      rw [obsEq_apply, obsEq_apply]
      exact (finIsoOfLabels_obs _ _ _ _).trans (oV a.val (x a))
    have r : HEq (obsEq γ (obsEq (chiR pin u v) x) (γ.idx ((chiR pin u v).idx a))) (x a) := by
      rw [obsEq_apply, obsEq_apply]
      exact (oβ _ _).trans (finIsoOfLabels_obs _ _ _ _)
    change obsEq (chiR pin' u' v')
        (obsEq (ψV.fin Finset.univ Finset.univ (fun _ => by simp)) x)
        ((chiR pin' u' v').idx ((ψV.fin Finset.univ Finset.univ (fun _ => by simp)).idx a)) =
      obsEq γ (obsEq (chiR pin u v) x)
        ((chiR pin' u' v').idx ((ψV.fin Finset.univ Finset.univ (fun _ => by simp)).idx a))
    rw [e₀] at l ⊢
    exact eq_of_heq (l.trans r.symm)
  have hQ : HA.tensorMap (vectorTransport (ψU.fin Finset.univ Finset.univ (fun _ => by simp)) R)
          (vectorTransport (ψV.fin Finset.univ Finset.univ (fun _ => by simp)) R) ≫
        prodQ pin' u' v' =
      prodQ pin u v ≫ vectorTransport (β.fin Finset.univ Finset.univ (fun _ => by simp)) R := by
    unfold prodQ
    rw [← Category.assoc, ← HA.tensorMap_comp, s₁, s₂, HA.tensorMap_comp, Category.assoc,
      Category.assoc]
    exact congrArg (HA.tensorMap (vectorTransport (chiL pin u v) R)
      (vectorTransport (chiR pin u v) R) ≫ ·)
      (vp_natural R (pin.atlas (le_refl u) (le_refl v)).lab (Set.range Sum.inl)
        (pin'.atlas (le_refl u') (le_refl v')).lab (Set.range Sum.inl) α γ
        (β.fin Finset.univ Finset.univ (fun _ => by simp)) hco)
  have lab' : ∀ c, labelAt (subB.atlas T' (prodStratum F.X d' u' v')).atlas.lab
        (prodIdx subB.index d' u' v' c) =
      labelAt (pin'.atlas (le_refl u') (le_refl v')).lab c := by
    intro c
    rw [prod_lab pin' u' v']
    cases c with
    | inl a => exact (data.ident.prod_isRestrictionOfProd d' u' v').2.1 a
    | inr b => exact (data.ident.prod_isRestrictionOfProd d' u' v').2.2.1 b
  have hW : prodW pin u v ≫
        vectorTransport (ψT.fin Finset.univ Finset.univ (fun _ => by simp)) R =
      vectorTransport (β.fin Finset.univ Finset.univ (fun _ => by simp)) R ≫
        prodW pin' u' v' := by
    have L := IsAdded.comp R (r₂ := ψT.idx) ψT.idx.injective
      (fun c => (img_label Atl e data hbase (hT c)).1)
      (fun c => (img_label Atl e data hbase (hT c)).2) (isAdded_prodW pin u v)
      (isAdded_vt R (data.seedAt _ _) ψT oT)
    have Rr := IsAdded.comp R (r₂ := prodIdx subB.index d' u' v')
      (data.ident.prod_isRestrictionOfProd d' u' v').1 lab'
      (fun c => (castSeed_heq (lab' c) _).symm)
      (isAdded_vt R (fun c => castSeed (lab' c)
        (data.seedAt T' (prodStratum F.X d' u' v') (prodIdx subB.index d' u' v' c))) β oβ)
      (isAdded_prodW pin' u' v')
    refine isAdded_unique_eq R (funext fun c => ?_) L Rr
    change ψT.idx (prodIdx subB.index d u v c) = prodIdx subB.index d' u' v' (β.idx c)
    rw [hβ]
    cases c with
    | inl a => exact Img.unique Atl e (hT _) (Img.left Atl e d d' (hU a))
    | inr b => exact Img.unique Atl e (hT _) (Img.right Atl e d d' hk (hV b))
  rw [obsProdApp_eq, obsProdApp_eq, Category.assoc, hW, ← Category.assoc, ← hQ, Category.assoc]

include hbase in
theorem act_prod (oc : ∀ t, ObsCoherent data t) {g : H} {T U V : FlowTriple P}
    (d : ProdDatum T U V)
    (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V))
    (hk : d'.k.val = d.k.val) (pin : ProductInput data d) (pin' : ProductInput data d')
    (p : ObsProdCoherent data pin) (p' : ObsProdCoherent data pin')
    (z : HA.EZCommutes (obsDiag (oc U)) (obsDiag (oc V)))
    (z' : HA.EZCommutes (obsDiag (oc (F.gen.triple g U))) (obsDiag (oc (F.gen.triple g V))))
    (φT : ChartActFamily data g T)
    (hφT : IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
    (φU : ChartActFamily data g U)
    (hφU : IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
    (φV : ChartActFamily data g V)
    (hφV : IsChartAct Atl (Resolution.incIdx e) hc data g V φV)
    (nT : ObsActNatural data φT) (nU : ObsActNatural data φU) (nV : ObsActNatural data φV) :
    obsProd p (oc U) (oc V) (oc T) z ≫ obsActOf Atl data oc φT nT =
      HA.tensorMap (obsActOf Atl data oc φU nU) (obsActOf Atl data oc φV nV) ≫
        obsProd p' (oc (F.gen.triple g U)) (oc (F.gen.triple g V)) (oc (F.gen.triple g T)) z' := by
  have hσ : ∀ (a : F.X.Strata U) (b : F.X.Strata V),
      F.strataAct g (prodStratum F.X d a b) =
        prodStratum F.X d' (F.strataAct g a) (F.strataAct g b) := fun a b =>
    translate_prodStratum (W := F.X) (act := fun z p => F.gen.act z g p) d d' hk
      (fun s => F.strataAct g s) (fun s => F.strataAct g s) (fun s => F.strataAct g s)
      (fun s => Atl.strataAct_translate g _ s) (fun s => Atl.strataAct_translate g _ s)
      (fun s => Atl.strataAct_translate g _ s) a b
  refine prod_square (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g U)
    (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g V)
    (F.strataAct g) (ResolutionPinning.strataAct_strictMono Atl g T)
    (fun x => prodStratum F.X d x.1 x.2) (prodStratum_strictMono d)
    (fun x => prodStratum F.X d' x.1 x.2) (prodStratum_strictMono d')
    (actHom (Atl := Atl) oc φU nU) (actHom (Atl := Atl) oc φV nV)
    (actHom (Atl := Atl) oc φT nT) (obsProdHom p (oc U) (oc V) (oc T))
    (obsProdHom p' (oc (F.gen.triple g U)) (oc (F.gen.triple g V)) (oc (F.gen.triple g T)))
    z z' (fun x => hσ x.1 x.2) (fun a b k => ?_)
  change HEq (obsProdApp data pin b.1 b.2 ≫ obsActApp data φT (prodStratum F.X d b.1 b.2))
    (HA.tensorMap (obsActApp data φU b.1) (obsActApp data φV b.2) ≫
      obsProdApp data pin' (F.strataAct g b.1) (F.strataAct g b.2))
  obtain ⟨ψU, hU, oU, eU⟩ := exists_act hφU b.1 rfl (F.strataAct g b.1) HEq.rfl
  obtain ⟨ψV, hV, oV, eV⟩ := exists_act hφV b.2 rfl (F.strataAct g b.2) HEq.rfl
  obtain ⟨ψT, hT, oT, eT⟩ := exists_act hφT (prodStratum F.X d b.1 b.2) rfl
    (prodStratum F.X d' (F.strataAct g b.1) (F.strataAct g b.2)) (heq_of_eq (hσ b.1 b.2))
  rw [eq_of_heq eU, eq_of_heq eV]
  refine (heq_comp rfl rfl (by rw [hσ]) HEq.rfl eT).trans (heq_of_eq ?_)
  exact act_prodApp hbase hk pin pin' ψU hU oU ψV hV oV ψT hT oT

end Laws

end ImplicitAtlas.Full.FA.AugmentedCoherence.ActObs

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full ImplicitAtlas.Full.FA

/-- XT3_FLOER_AUG_ACT_OBS: the maps of obstruction complexes given by the action of `H` are
natural in `u`, unital, multiplicative, and commute with the face and product maps. -/
theorem actObs :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (_ : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (_ : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (_ : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (_ : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (_ : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (_ : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (oc : ∀ t, AugmentedFlow.ObsCoherent data t),
    (∀ (g : H) (t : FlowTriple P) (φ : ResolutionPinning.ChartActFamily data g t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ),
      ResolutionPinning.ObsActNatural data φ) ∧
    (∀ (t : FlowTriple P) (φ : ResolutionPinning.ChartActFamily data 1 t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data 1 t φ)
      (n : ResolutionPinning.ObsActNatural data φ),
      HEq (ResolutionPinning.obsActOf Atl data oc φ n) (𝟙 (AugmentedFlow.augObs (oc t)))) ∧
    (∀ (g h : H) (t : FlowTriple P)
      (φ₁ : ResolutionPinning.ChartActFamily data h t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data h t φ₁)
      (φ₂ : ResolutionPinning.ChartActFamily data g (F.gen.triple h t))
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g (F.gen.triple h t) φ₂)
      (φ₃ : ResolutionPinning.ChartActFamily data (g * h) t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data (g * h) t φ₃)
      (n₁ : ResolutionPinning.ObsActNatural data φ₁) (n₂ : ResolutionPinning.ObsActNatural data φ₂)
      (n₃ : ResolutionPinning.ObsActNatural data φ₃),
      HEq (ResolutionPinning.obsActOf Atl data oc φ₃ n₃)
        (ResolutionPinning.obsActOf Atl data oc φ₁ n₁ ≫
          ResolutionPinning.obsActOf Atl data oc φ₂ n₂)) ∧
    (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)) (_ : d'.k.val = d.k.val)
      (f : AugmentedFlow.ObsFaceCoherent data d) (f' : AugmentedFlow.ObsFaceCoherent data d')
      (φT : ResolutionPinning.ChartActFamily data g T)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
      (φU : ResolutionPinning.ChartActFamily data g U)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
      (nT : ResolutionPinning.ObsActNatural data φT)
      (nU : ResolutionPinning.ObsActNatural data φU),
      AugmentedFlow.obsFace f (oc U) (oc T) ≫ ResolutionPinning.obsActOf Atl data oc φT nT =
        ResolutionPinning.obsActOf Atl data oc φU nU ≫
          AugmentedFlow.obsFace f' (oc (F.gen.triple g U)) (oc (F.gen.triple g T))) ∧
    (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V))
      (_ : d'.k.val = d.k.val) (_ : HEq d'.q (F.gen.act _ g d.q))
      (pin : AugmentedFlow.ProductInput data d) (pin' : AugmentedFlow.ProductInput data d')
      (p : AugmentedFlow.ObsProdCoherent data pin) (p' : AugmentedFlow.ObsProdCoherent data pin')
      (z : HA.EZCommutes (AugmentedFlow.obsDiag (oc U)) (AugmentedFlow.obsDiag (oc V)))
      (z' : HA.EZCommutes (AugmentedFlow.obsDiag (oc (F.gen.triple g U)))
        (AugmentedFlow.obsDiag (oc (F.gen.triple g V))))
      (φT : ResolutionPinning.ChartActFamily data g T)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g T φT)
      (φU : ResolutionPinning.ChartActFamily data g U)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g U φU)
      (φV : ResolutionPinning.ChartActFamily data g V)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g V φV)
      (nT : ResolutionPinning.ObsActNatural data φT)
      (nU : ResolutionPinning.ObsActNatural data φU)
      (nV : ResolutionPinning.ObsActNatural data φV),
      AugmentedFlow.obsProd p (oc U) (oc V) (oc T) z ≫
          ResolutionPinning.obsActOf Atl data oc φT nT =
        HA.tensorMap (ResolutionPinning.obsActOf Atl data oc φU nU)
            (ResolutionPinning.obsActOf Atl data oc φV nV) ≫
          AugmentedFlow.obsProd p' (oc (F.gen.triple g U)) (oc (F.gen.triple g V))
            (oc (F.gen.triple g T)) z') := by
  intro Z P H _ F Atl B _ subB _ e hc _ _ R _ data _ _ _ hbase oc
  refine ⟨fun g t φ hφ => ActObs.act_natural hbase hφ,
    fun t φ hφ n => ActObs.act_unit oc φ hφ n,
    fun g h t φ₁ h₁ φ₂ h₂ φ₃ h₃ n₁ n₂ n₃ => ActObs.act_mul hbase oc φ₁ h₁ φ₂ h₂ φ₃ h₃ n₁ n₂ n₃,
    fun g T U d d' hk f f' φT hT φU hU nT nU =>
      ActObs.act_face hbase oc d d' hk f f' φT hT φU hU nT nU,
    fun g T U V d d' hk _ pin pin' p p' z z' φT hT φU hU φV hV nT nU nV =>
      ActObs.act_prod hbase oc d d' hk pin pin' p p' z z' φT hT φU hU φV hV nT nU nV⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence

end
