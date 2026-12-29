import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Combined
import ImplicitAtlas.Specs.Full.FA.AugCornerValueParts
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Support

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt bdMap_evalAt)
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

section Flags
variable {S : Type} [PartialOrder S] {p : ℕ} (σ : BarFlag S p) (s : S)
  (hlt : σ (Fin.last p) < s)

abbrev appendTop : Fin (p+2) → S :=
  Fin.cases (σ 0) (fun j => Fin.snoc (α := fun _ => S) σ s j.succ)

theorem appendTop_eq : appendTop σ s = Fin.snoc (α := fun _ => S) σ s := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact (Fin.snoc_castSucc (α := fun _ => S) s σ (0 : Fin (p+1))).symm

abbrev snocFlag (hlt : σ (Fin.last p) < s) : BarFlag S (p+1) :=
  OrderEmbedding.ofStrictMono (appendTop σ s) (by
    rw [appendTop_eq]
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · exact fun h => (not_lt_of_ge (Fin.le_last j) h).elim
    · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (σ.monotone (Fin.le_last _)).trans_lt hlt
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact σ.strictMono h)

theorem snocFlag_cast (i : Fin (p+1)) : snocFlag σ s hlt i.castSucc = σ i :=
  (congrFun (appendTop_eq σ s) i.castSucc).trans (Fin.snoc_castSucc (α := fun _ => S) s σ i)

theorem snocFlag_last : snocFlag σ s hlt (Fin.last (p+1)) = s :=
  (congrFun (appendTop_eq σ s) _).trans (Fin.snoc_last (α := fun _ => S) s σ)

theorem snocFlag_zero : snocFlag σ s hlt 0 = σ 0 := rfl

theorem snocFlag_face : flagFace (snocFlag σ s hlt) (Fin.last (p+1)) = σ := by
  refine DFunLike.ext _ _ fun i => ?_
  change snocFlag σ s hlt ((Fin.last (p+1)).succAbove i) = _
  rw [Fin.succAbove_last, snocFlag_cast]

theorem first_lt {τ : BarFlag S (p+1)} (h : flagFace τ 0 = σ) : τ 0 < σ 0 := by
  have e : τ ((0 : Fin (p+2)).succAbove 0) = σ 0 := DFunLike.congr_fun h 0
  rw [← e]
  exact τ.strictMono (Fin.pos_of_ne_zero (Fin.succAbove_ne _ _))
end Flags

variable (c : GeomContext) (t : FlowTriple c.P) {a b b' : c.F.X.Strata t}

theorem evalAt_right (h : a ≤ b) (i : a ≤ b') (r : b' ≤ b) (ha : a.codim ≠ 0)
    (x : Pt c t a) :
    bdMap c.data t h i le_rfl r ≫ evalAt c t i (fun e => ha e.1) x =
      evalAt c t h (fun e => ha e.1) x := by
  have hne : ¬ IsTopPair a b' := fun e => ha e.1
  rw [bdMap, dif_neg hne]
  simp only [evalAt, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [AugmentedFlow.shiftMap_comp, ← Category.assoc (relMap _ _ _ _ _ _),
      relMap_extend (c.coh t) h i le_rfl r (le_refl a) i, pushMap_self]
  erw [Category.comp_id]
  rfl

theorem cast_eq_iso {R : Type} [CommRing R] (C : ComplexOf R) {i j : ℤ} (e : i = j)
    (x : C.X i) : castX C e x = (C.XIsoOfEq e).hom.hom x := by
  subst e
  rfl

private theorem generic_eval {R : Type} [CommRing R] {B C D E : ComplexOf R}
    {n k : ℤ} (g : B ⟶ shiftCx k C) (f : C ⟶ D) (r : D ⟶ E)
    (e : n - k = 0) (z : B.X n) :
    localMap (g ≫ AugmentedFlow.shiftMap (f ≫ r) k) e z =
      ((π E).comp (r.f 0).hom) ((f.f 0).hom ((C.XIsoOfEq e).hom.hom ((g.f n).hom z))) := by
  change π E (castX E e (((f ≫ r).f (n-k)).hom ((g.f n).hom z))) = _
  rw [castX_hom_f, cast_eq_iso]
  rfl

theorem evalAt_apply (h : a ≤ b) (hn : ¬ IsTopPair a b) (x : Pt c t a)
    {n : ℤ} (e : n - a.codim = 0) (z : (bdTerm c.data t h).X n) :
    localMap (evalAt c t h hn x) e z =
      readout c t x (((extendMap c.data t (le_refl a) h).f 0).hom
        (((relV c.data t h).XIsoOfEq e).hom.hom
          (((eqToHom (bdTerm_of_not c.data t h hn)).f n).hom z))) := by
  exact generic_eval (C := relV c.data t h) (k := a.codim)
    (eqToHom (bdTerm_of_not c.data t h hn)) (extendMap c.data t (le_refl a) h)
    (restriction c t x) e z


variable {p : ℕ}

def onFlag (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p+1)
    (x : Pt c t (σ 0)) :
    flagSum (bdDiag (c.coh t)) (0+1) →ₗ[c.R] Q (stalk c t x) :=
  (localMap (evalAt c t (σ.monotone (Fin.zero_le (Fin.last p)))
    (fun e => by have := e.1; omega) x)
    (show (0:ℤ)+1+p-((σ 0).codim:ℤ) = 0 by omega)).comp
      (flagComp (bdDiag (c.coh t)) (0+1) p σ)


private theorem scale_rule {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (p : ℕ) (v : M) :
    -((-1:R)^(p+1) • v) = (-1:ℤ)^p • v := by
  rw [pow_succ, mul_neg_one, neg_smul, neg_neg, ← Int.cast_negOne (R := R),
      ← Int.cast_pow, Int.cast_smul_eq_zsmul]

/-- Only the final deletion of a flag with the top stratum appended survives. -/
theorem onFlag_d (h : c.F.X.Supp t)
    (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p+1)
    (hl : σ (Fin.last p) ≠ c.top t h)
    (x : Pt c t (σ 0)) (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩)
    (β : flagSum (bdDiag (c.coh t)) 0) :
    let τ := snocFlag σ (c.top t h) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X t h _) hl)
    onFlag c t σ hc x (flagD (bdDiag (c.coh t)) 0 β) =
      (-1 : c.R)^(p+1) • readout c t x
        (((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (p+1))))).f 0).hom
          (cornerComponent c t (p+1) (by omega) τ hc β)) := by
  intro τ
  have hf : flagFace τ (Fin.last (p+1)) = σ := snocFlag_face _ _ _
  have hτ : τ (Fin.last (p+1)) = c.top t h := snocFlag_last _ _ _
  have hr : σ (Fin.last p) ≤ τ (Fin.last (p+1)) := by
    rw [hτ]
    exact FModule.Strata.le_top c.F.X t h _
  have ha : (σ 0).codim ≠ 0 := by omega
  let H := σ.monotone (Fin.zero_le (Fin.last p))
  let φ := evalAt c t H (fun e => ha e.1) x
  have e : (0:ℤ)+1+p-((σ 0).codim:ℤ) = 0 := by omega
  have hzero : ∀ (η : BarFlag (c.F.X.Strata t) (p+1)) (l : η 0 ≤ σ 0)
      (r : σ (Fin.last p) ≤ η (Fin.last (p+1))), flagFace η 0 = σ →
      ∀ z : (flagValue (bdDiag (c.coh t)) η).X (0+1+(p:ℤ)),
        localMap φ e (((flagMapTo (bdDiag (c.coh t)) η σ l r).f (0+1+(p:ℤ))).hom z) = 0 := by
    intro η l r hη z
    have hlt := first_lt σ hη
    apply localMap_vanish
    exact bdMap_evalAt c t _ H l r hlt.ne (fun e => ha e.1) (fun h0 => by
      have hh := FModule.Strata.codim_strictAnti hlt
      have := h0.1
      omega) x hx
  have hd := flagComp_flagD (G := bdDiag (c.coh t)) 0 p σ τ hf (le_refl (σ 0)) hr
    (localMap φ e) (localMap_d φ e (0+(p:ℤ)) (by omega))
    (coface_unique c h σ hc hl τ hf hτ) hzero β
  have hmap : flagMapTo (bdDiag (c.coh t)) τ σ (le_refl (σ 0)) hr ≫ φ =
      evalAt c t (τ.monotone (Fin.zero_le (Fin.last _))) (fun e => ha e.1) x :=
    evalAt_right c t _ H hr ha x
  rw [localMap_comp, hmap, localMap_cast] at hd
  have hcorner :
      localMap (evalAt c t (τ.monotone (Fin.zero_le (Fin.last _))) (fun h => ha h.1) x)
        (show (0:ℤ)+((p+1:ℕ):ℤ)-((σ 0).codim:ℤ) = 0 by omega)
        (flagComp (bdDiag (c.coh t)) 0 (p+1) τ β) =
        readout c t x
          (((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (p+1))))).f 0).hom
            (cornerComponent c t (p+1) (by omega) τ hc β)) :=
    evalAt_apply c t (τ.monotone (Fin.zero_le (Fin.last _))) (fun h => ha h.1) x
      (n := 0+((p+1:ℕ):ℤ)) (by change (0:ℤ)+((p+1:ℕ):ℤ)-((σ 0).codim:ℤ) = 0; omega)
      (flagComp (bdDiag (c.coh t)) 0 (p+1) τ β)
  exact hd.trans (congrArg (fun z => ((-1:c.R)^(p+1)) • z) hcorner)

/-- Only the final deletion of a flag with the top stratum appended survives. -/
theorem beta_readout (h : c.F.X.Supp t)
    (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p+1)
    (hl : σ (Fin.last p) ≠ c.top t h)
    (x : Pt c t (σ 0)) (hx : (c.subB.atlas t (σ 0)).baseStrata.level x.val = ⟨σ 0, le_refl _⟩)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (β : flagSum (bdDiag (c.coh t)) 0) (κ : flagSum (c.below t h) (0+1))
    (hβ : BetaEq c t h W β κ) :
    let τ := snocFlag σ (c.top t h) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X t h _) hl)
    onFlag c t σ hc x (c.incl t h (0+1) κ) =
      (-1 : ℤ)^p • readout c t x
        (((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (p+1))))).f 0).hom
          (cornerComponent c t (p+1) (by omega) τ hc β)) := by
  intro τ
  have htop : ∀ v, flagComp (bdDiag (c.coh t)) (0+1) p σ
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom v) = 0 :=
    fun v => flagComp_vertexIncl_eq_zero (bdDiag (c.coh t)) (c.top t h) (0+1)
      (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
        ⟨c.codim_top t h, c.codim_top t h⟩).symm).f 1).hom v) p σ hl
  have htop' : ∀ v, onFlag c t σ hc x
      (((bdTop (c.coh t) (c.top t h) (c.codim_top t h)).f 1).hom v) = 0 := by
    intro v
    unfold onFlag
    rw [LinearMap.comp_apply]
    erw [htop v]
    exact map_zero _
  unfold BetaEq at hβ
  rw [hβ, id_eq, map_sub, map_neg, htop', neg_zero, zero_sub, onFlag_d c t h σ hc hl x hx β]
  exact scale_rule (R := c.R) p _

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3000

variable (c : GeomContext) {T X : FlowTriple c.P}

private theorem beta_add {M : Type} [AddCommGroup M] (a b w : M) :
    a = -(-(a+w)-b)-(b+w) := by abel

theorem beta_of_basic {t : FlowTriple c.P} (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (w : flagSum (bdDiag (c.coh t)) 0)
    (hw : (μ : flagSum (bdDiag (c.coh t)) (0+1)) =
      c.incl t h (0+1) κ + flagD (bdDiag (c.coh t)) 0 w) :
    ∃ u W, ConeValueHyp c t h u W ∧
      ∃ (b : flagSum (bdDiag (c.coh t)) 0) (r : (augRel (c.coh t)).X (-1)),
      BetaEq c t h W (b+w) κ ∧
      ((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 =
        y + ((augArrow (c.coh t)).f 0).hom b + ((augRel (c.coh t)).d (-1) 0).hom r := by
  obtain ⟨u,W,hu,b,r,h1,h2⟩ := hb.2.2
  refine ⟨u,W,hu,b,r,?_,h2⟩
  have hD : ((augBd (c.coh t)).d 0 1).hom b = flagD (bdDiag (c.coh t)) 0 b := by
    change ((totalDiagram (bdDiag (c.coh t))).d 0 (0+1)).hom b = _
    erw [totalDiagram_d]
    rfl
  unfold BetaEq
  rw [id_eq, h1, hD, hw, map_add]
  exact beta_add _ _ _

/-- Pointwise comparison with the coefficient of (7.2.5). The statement uses
the two signed relative representatives provided by corner evaluation. -/
theorem point_compare (d : FaceDatum T X) (hT : c.F.X.Supp T) (hX : c.F.X.Supp X)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p) (hσ : σ (Fin.last p) = c.top X hX)
    (hc : (σ 0).codim = p) (τ : BarFlag (c.F.X.Strata T) (p+1))
    (hτ : τ (Fin.last (p+1)) = c.top T hT)
    (hface : ∀ i : Fin (p+1), τ i.castSucc = faceStratum c.F.X d (σ i))
    (x : Pt c X (σ 0)) (hx : (c.subB.atlas X (σ 0)).baseStrata.level x.val = ⟨σ 0,le_refl _⟩)
    (x' : Pt c T (faceStratum c.F.X d (σ 0)))
    (hx' : (c.subB.atlas T (faceStratum c.F.X d (σ 0))).baseStrata.level x'.val =
      ⟨faceStratum c.F.X d (σ 0),le_refl _⟩)
    (he : x'.val.val = c.F.X.toFModuleData.faceMap d x.val.val)
    (z : CornerSpace c.F.toFlowCategoryDiagram T (τ 0)) (hz : z.val = x'.val.val)
    (v : ↥((c.ω.O T (faceStratum c.F.X d (σ 0))).fiber x'.val))
    (hv : HEq v (cornerSection c T hT (p+1) τ hτ z))
    (u : GA.NormalProductLaws (closedA c.data X (le_refl (σ 0))) c.R)
    (u' : GA.NormalProductLaws (closedA c.data T (le_refl (faceStratum c.F.X d (σ 0)))) c.R)
    (y : (relV c.data X (le_refl (σ 0))).X 0)
    (y' : (relV c.data T (le_refl (faceStratum c.F.X d (σ 0)))).X 0)
    (hy : atValue c X (σ 0) x u
      ((-cornerSign c X p) • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c X hX p σ hσ x.val)) y)
    (hy' : atValue c T (faceStratum c.F.X d (σ 0)) x' u'
      (cornerSign c T (p+1) • ((1 : c.R) ⊗ₜ[ℤ] v)) y') :
    (-1 : ℤ)^p • readout c T x' y' + SystemLift.eps T d.k.val •
      readout c T x' (((faceVirtual c.data d (le_refl (σ 0))).f 0).hom y) = 0 := by
  obtain ⟨V,hV,hfaceV⟩ := AugBoundaryCorner.CoherenceFace.cornerCoherenceFace
    c d hT hX p σ hσ hc τ hface hτ x hx x'.val z he hz
  let ε := SystemLift.eps T d.k.val
  have hV' : V = (-ε) • v := by
    apply eq_of_heq
    refine hV.trans ?_
    exact AugBoundaryCorner.CoherenceFace.zsmul_heq (AugBoundaryCorner.CoherenceFace.core c) T _ _ (hface 0) _ _ hz _ _ hv.symm _
  have hf := faceValue c d _ x hx x' he _ V hfaceV (-cornerSign c X p)
    (by rw [neg_mul_neg, sign_sq]) u u' y hy
  have hf' := atValue_scale c T _ x' u' (-ε) (by rw [neg_mul_neg]; exact parity_sq c T _) hf
  have ht := atValue_scale c T _ x' u' ((-1 : ℤ)^p)
    (by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]) hy'
  have eq : (-1 : ℤ)^p * cornerSign c T (p+1) =
      -ε * (-cornerSign c X p * -ε) := by
    have h1 : ε * ε = 1 := parity_sq c T _
    have h2 : (-1 : ℤ)^p * (-1)^p = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [cornerSign_face c d p, pow_succ]
    linear_combination (cornerSign c X p) * h1 - (cornerSign c X p) * h2
  have htens : (1 : c.R) ⊗ₜ[ℤ] V = -ε • ((1 : c.R) ⊗ₜ[ℤ] v) := by
    rw [hV']
    exact map_zsmul (TensorProduct.mk ℤ c.R _ 1) _ _
  rw [smul_smul, eq] at ht
  rw [htens, smul_smul, smul_smul, mul_assoc] at hf'
  have key := atValue_unique c T x' hx' u' ht hf'
  rw [map_zsmul, map_zsmul, neg_zsmul] at key
  exact eq_neg_iff_add_eq_zero.mp key

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 5000

section Cone
variable {R : Type} [CommRing R] {C D : ComplexOf R} (f : C ⟶ D)

theorem cone_snd (h : Subsingleton (C.X (0+1))) (w : (HA.cone f).cycles 0) :
    ∃ z : D.cycles 0, (D.iCycles 0).hom z = (((HA.cone f).iCycles 0).hom w).2 ∧
      HomologicalComplex.cyclesMap (HA.coneIncl f) 0 z = w := by
  let a := ((HA.cone f).iCycles 0).hom w
  have he : a.1 = 0 := h.elim _ _
  have hcl : ((HA.cone f).d 0 (0+1)).hom a = 0 :=
    LongExact.d_iCycles_apply _ _ _
  have hcl' : (D.d 0 (0+1)).hom a.2 = 0 := by
    have hs := congrArg Prod.snd hcl
    change (HA.coneD f 0 (a.1,a.2)).2 = 0 at hs
    rw [HA.coneD_apply] at hs
    simpa only [he, map_zero, zero_add, add_zero] using hs
  obtain ⟨z,hz'⟩ := PureGluingProof.exists_cycle 0 _ hcl'
  refine ⟨z,hz',?_⟩
  apply LongExact.iCycles_injective 0
  refine (LongExact.iCycles_map (HA.coneIncl f) 0 z).trans ?_
  exact (HA.coneIncl_apply f 0 _).trans (Prod.ext he.symm hz')

theorem cone_incl_snd (z : D.cycles 0) :
    (((HA.cone f).iCycles 0).hom (HomologicalComplex.cyclesMap (HA.coneIncl f) 0 z)).2 =
      (D.iCycles 0).hom z := by
  exact congrArg Prod.snd ((LongExact.iCycles_map (HA.coneIncl f) 0 z).trans
    (HA.coneIncl_apply f 0 _))

end Cone

theorem cone_interior {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (U : GA.UnitsAt A.lab R) (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R U).app (fullSupport _))).cycles 0)
    (x : X) (hbd : x ∉ A.boundary)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop)
    (hv : IsConeValueAt A R U u W x int bdv) :
    ∃ z : ((virtualRel A R U).obj (pointK x)).cycles 0,
      (((virtualRel A R U).obj (pointK x)).iCycles 0).hom z =
      (((virtualRel A R U).res (fullSupport _) (pointK x) (Set.subset_univ _)).f 0).hom
        ((((HA.cone ((virtualBoundaryArrow A R U).app (fullSupport _))).iCycles 0).hom W).2) ∧
      IsRelValueAt A R U u x z int := by
  let V := virtualBoundaryArrow A R U
  let r := (HA.kCone V).res (fullSupport _) (pointK x) (Set.subset_univ _)
  have hb := Pair.Squares.bd_subsingleton A R U (pointK x)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hbd) (0+1)
  let i := HA.coneIncl (V.app (pointK x))
  obtain ⟨z,hz,he⟩ := cone_snd (V.app (pointK x)) hb (HomologicalComplex.cyclesMap r 0 W)
  refine ⟨z,hz.trans ?_,?_⟩
  · exact congrArg Prod.snd (LongExact.iCycles_map r 0 W)
  · intro I y p hy hN b zx hb' hzx
    refine hv.1 I y p hy hN b (HomologicalComplex.cyclesMap i 0 zx) ?_ ?_
    · dsimp only [i, V]
      rw [cone_incl_snd]
      exact hb'
    · refine (LongExact.map_π r 0 W).trans ?_
      rw [← he]
      exact (LongExact.map_π i 0 z).symm.trans
        ((congrArg (HomologicalComplex.homologyMap i 0).hom hzx).trans (LongExact.map_π i 0 zx))

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

theorem top_value
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (hv : ConeValueHyp c t h u W)
    (x : Pt c t (c.top t h))
    (hx : (c.subB.atlas t (c.top t h)).baseStrata.level x.val = ⟨c.top t h, le_refl _⟩) :
    atValue c t (c.top t h) x u
      (GA.sectionValue (c.ω.O t (c.top t h)) c.R x.val (c.sigma t h))
      ((((HA.cone (c.vArrow t h)).iCycles 0).hom W).2) := by
  let s := c.top t h
  let A := closedA c.data t (le_refl s)
  let U := c.data.units t s
  have hbd : x ∉ A.boundary := by
    intro hx0
    have hh : (c.subB.atlas t s).chartLevel ∅ ((c.subB.atlas t s).atlas.base x.val) <
        ⟨s, le_refl s⟩ := hx0
    rw [(c.subB.atlas t s).agree.2.1 x.val, hx] at hh
    exact lt_irrefl _ hh
  exact cone_interior A c.R U u W x hbd _ _ (hv x)

end ImplicitAtlas.Full.FA.AugBoundaryFace
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t) {p : ℕ}

def relRead (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p) :
    (augRel (c.coh t)).X 0 →ₗ[c.R] (relV c.data t (le_refl (σ 0))).X 0 :=
  ((extendMap c.data t (le_refl (σ 0)) (σ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom.comp
    ((castX (relV c.data t (σ.monotone (Fin.zero_le (Fin.last p))))
      (show (0:ℤ)+p-((σ 0).codim:ℤ) = 0 by omega)).comp
      (flagComp (relDiag (c.coh t)) 0 p σ))

theorem relRead_pos (σ : BarFlag (c.F.X.Strata t) p) (hc : (σ 0).codim = p)
    (hp : 1 ≤ p) (w : (relV c.data t (le_refl (c.top t h))).X 0)
    (b : flagSum (bdDiag (c.coh t)) 0) :
    relRead c t σ hc (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom w -
      ((augArrow (c.coh t)).f 0).hom b) =
      -(((extendMap c.data t (le_refl (σ 0)) (σ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
        (cornerComponent c t p hp σ hc b)) := by
  have h0 : flagComp (relDiag (c.coh t)) 0 p σ
      (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom w) = 0 :=
    flagComp_gen_len σ (vertexFlag (c.top t h)) (by omega) _
  have hn : ¬ IsTopPair (σ 0) (σ (Fin.last p)) := fun e => by have := e.1; omega
  have h1 := flagComp_flagSumMap (bdArrow (c.coh t)) 0 p σ b
  change _ = ((bdArrowApp c.data t (σ.monotone (Fin.zero_le (Fin.last p)))).f _).hom _ at h1
  rw [bdArrowApp, dif_neg hn] at h1
  rw [map_sub]
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [h0]
  simp only [map_zero, zero_sub]
  erw [h1]
  rw [cast_eq_iso]
  rfl

private theorem unshift_zero {R : Type} [CommRing R] {D : ComplexOf R} {k : ℤ}
    (hk : k = 0) (x : D.X 0) :
    castX D (show 0+(↑(0:ℕ):ℤ)-k = 0 by omega)
      (castX (shiftCx k D) (show (0:ℤ) = 0+(↑(0:ℕ):ℤ) by omega)
        (((toShift k hk D).f 0).hom x)) = x := by
  subst k
  rfl

theorem relRead_vertex (s : c.F.X.Strata t) (hs : s.codim = 0)
    (w : (relV c.data t (le_refl s)).X 0) :
    relRead c t (vertexFlag s) hs (((relTop (c.coh t) s hs).f 0).hom w) = w := by
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [flagComp_vertexIncl_self, (c.coh t).extend_self]
  exact unshift_zero (D := relV c.data t (le_refl s)) (k := s.codim) (by omega) w

theorem relRead_bd (s : c.F.X.Strata t) (hs : s.codim = 0)
    (b : flagSum (bdDiag (c.coh t)) 0) :
    ∃ w : (bdV c.data t (le_refl s)).X 0,
      relRead c t (vertexFlag s) hs (((augArrow (c.coh t)).f 0).hom b) =
      (((virtualBoundaryArrow (closedA c.data t (le_refl s)) c.R
        (c.data.units t s)).app (fullSupport _)).f 0).hom w := by
  have h1 := flagComp_flagSumMap (bdArrow (c.coh t)) 0 0 (vertexFlag s) b
  change _ = ((bdArrowApp c.data t (le_refl s)).f _).hom _ at h1
  rw [bdArrowApp, dif_pos (show IsTopPair s s from ⟨hs,hs⟩)] at h1
  let w := ((eqToHom (bdTerm_top c.data t (le_refl s) ⟨hs,hs⟩)).f 0).hom
    (flagComp (bdDiag (c.coh t)) 0 0 (vertexFlag s) b)
  refine ⟨w, ?_⟩
  unfold relRead
  simp only [LinearMap.comp_apply]
  erw [h1, (c.coh t).extend_self]
  exact unshift_zero (D := relV c.data t (le_refl s)) (k := s.codim) (by omega) _

theorem value_at_vertex
    (u : GA.NormalProductLaws (closedA c.data t (le_refl (c.top t h))) c.R)
    (W : (HA.cone (c.vArrow t h)).cycles 0)
    (hv : ConeValueHyp c t h u W)
    (x : Pt c t (c.top t h))
    (hx : (c.subB.atlas t (c.top t h)).baseStrata.level x.val = ⟨c.top t h, le_refl _⟩)
    (b : flagSum (bdDiag (c.coh t)) 0) :
    atValue c t (c.top t h) x u
      (GA.sectionValue (c.ω.O t (c.top t h)) c.R x.val (c.sigma t h))
      (relRead c t (vertexFlag (c.top t h)) (c.codim_top t h)
        (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 - ((augArrow (c.coh t)).f 0).hom b)) := by
  obtain ⟨z,hz,hl⟩ := top_value c t h u W hv x hx
  obtain ⟨w,hw⟩ := relRead_bd c t (c.top t h) (c.codim_top t h) b
  rw [map_sub, relRead_vertex, hw]
  refine ⟨z, ?_,hl⟩
  let s := c.top t h
  let A := closedA c.data t (le_refl s)
  let U := c.data.units t s
  let V := virtualBoundaryArrow A c.R U
  have hbd : x ∉ A.boundary := by
    intro hx0
    have hh : (c.subB.atlas t s).chartLevel ∅ ((c.subB.atlas t s).atlas.base x.val) <
        ⟨s, le_refl s⟩ := hx0
    rw [(c.subB.atlas t s).agree.2.1 x.val, hx] at hh
    exact lt_irrefl _ hh
  have hb := Pair.Squares.bd_subsingleton A c.R U (pointK x)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hbd) 0
  have hn := V.naturality (fullSupport _) (pointK x) (Set.subset_univ _)
  have hh := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hn 0) w
  rw [map_sub, hz]
  refine (sub_zero _).symm.trans (congrArg (_ - ·) ?_)
  exact (map_zero ((V.app (pointK x)).f 0).hom).symm.trans
    ((congrArg ((V.app (pointK x)).f 0).hom (hb.elim _ _)).trans hh)
end ImplicitAtlas.Full.FA.AugBoundaryFace
end
open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal (flagShift)
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt bdMap_evalAt)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 6000

variable (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    {a b : c.F.X.Strata X} {p : ℕ}

abbrev lifted (σ : BarFlag (c.F.X.Strata X) p) :=
  pushFlag (faceStratum c.F.X d) (faceStratum_strictMono (D := c.F.toFlowCategoryDiagram) d) σ

theorem lift_codim (σ : BarFlag (c.F.X.Strata X) p) (hc : (σ 0).codim = p) :
    (lifted c d σ 0).codim = p + 1 :=
  (codim_faceStratum (D := c.F.toFlowCategoryDiagram) d (σ 0)).trans (congrArg (· + 1) hc)

abbrev FH := faceHom (c.faces d).face (c.coh X) (c.coh T)

theorem faceMap_component (σ : BarFlag (c.F.X.Strata X) p) (y : (augRel (c.coh X)).X 0) :
    flagComp (bdDiag (c.coh T)) (0+1) p (lifted c d σ)
      (((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom y) =
    castX (flagValue (bdDiag (c.coh T)) (lifted c d σ))
      (show (0:ℤ)+p- -1 = 0+1+p by omega)
      ((((FH c d).app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f
        (0+(p:ℤ))).hom (flagComp (relDiag (c.coh X)) 0 p σ y)) := by
  let G := bdDiag (c.coh T)
  let hφ := faceStratum_strictMono (D := c.F.toFlowCategoryDiagram) d
  change flagComp G (0 - -1) p (lifted c d σ)
    (flagShift (shiftDiagram (-1) G) G (- -1)
      (fun a b h m m' _ => castX (G.obj a b h) (show m - -1 = m' by omega))
      0 (0 - -1) (by omega)
      (reindexSum _ hφ (shiftDiagram (-1) G) 0 (flagSumMap (FH c d) 0 y))) = _
  rw [flagComp_flagShift]
  unfold lifted
  rw [flagComp_reindexSum _ _ (faceInj c d), flagComp_flagSumMap]
  rfl

/-- Read a source flag after applying the component of the face diagram and before reindexing. -/
def readFace (h : a ≤ b) (x : Pt c T (faceStratum c.F.X d a))
    {n : ℤ} (e : n - (a.codim : ℤ) = 0) :
    (relTerm c.data X h).X n →ₗ[c.R] Q (stalk c T x) :=
  (localMap (evalAt c T (faceStratum_mono c.F.X d h) (not_isTopPair_face
    (D := c.F.toFlowCategoryDiagram) d a b) x)
      (show n - -1 - ((faceStratum c.F.X d a).codim : ℤ) = 0 by
        rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega)).comp
    (((FH c d).app a b h).f n).hom

theorem onFlag_face (σ : BarFlag (c.F.X.Strata X) p) (hc : (σ 0).codim = p)
    (x : Pt c T (faceStratum c.F.X d (σ 0))) (y : (augRel (c.coh X)).X 0) :
    onFlag c T (lifted c d σ) (lift_codim c d σ hc) x
      (((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom y) =
    readFace c d (σ.monotone (Fin.zero_le (Fin.last p))) x
      (show (0:ℤ)+p-((σ 0).codim:ℤ) = 0 by omega) (flagComp (relDiag (c.coh X)) 0 p σ y) := by
  unfold onFlag
  rw [LinearMap.comp_apply]
  refine Eq.trans (congrArg (localMap
    (evalAt c T (faceStratum_mono c.F.X d (σ.monotone (Fin.zero_le (Fin.last p))))
      (not_isTopPair_face (D := c.F.toFlowCategoryDiagram) d (σ 0) (σ (Fin.last p))) x)
    (n := 0+1+(p:ℤ)) (by rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega))
    (faceMap_component c d σ y)) ?_
  exact localMap_cast
    (evalAt c T (faceStratum_mono c.F.X d (σ.monotone (Fin.zero_le (Fin.last p))))
      (not_isTopPair_face (D := c.F.toFlowCategoryDiagram) d (σ 0) (σ (Fin.last p))) x)
    (n := 0+1+(p:ℤ)) (by rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega)
    (m := 0+(p:ℤ)- -1) (by omega)
    ((((FH c d).app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f
      (0+(p:ℤ))).hom (flagComp (relDiag (c.coh X)) 0 p σ y))

private theorem cancel_shift {R : Type} [CommRing R] {B C : ComplexOf R} (e : B = C)
    (n : ℤ) (v : C.X (n - -1)) :
    ((eqToHom e).f (n - -1)).hom
      (((eqToHom (congrArg (shiftCx (-1)) e.symm)).f n).hom v) = v := by
  subst e
  rfl

private theorem cast_cast {R : Type} [CommRing R] {C : ComplexOf R} {i j k : ℤ}
    (e : i = j) (e' : j = k) (v : C.X i) :
    (C.XIsoOfEq e').hom.hom ((C.XIsoOfEq e).hom.hom v) = castX C (e.trans e') v := by
  subst e
  subst e'
  rfl

private theorem fh_apply (h : a ≤ b) (n : ℤ)
    (e' : n - -1 - ((faceStratum c.F.X d a).codim : ℤ) = 0)
    (e : n - (a.codim : ℤ) = 0) (z : (relTerm c.data X h).X n) :
    ((relV c.data T (faceStratum_mono c.F.X d h)).XIsoOfEq e').hom.hom
      (((eqToHom (bdTerm_of_not c.data T (faceStratum_mono c.F.X d h)
        (not_isTopPair_face (D := c.F.toFlowCategoryDiagram) d a b))).f (n - -1)).hom
        ((((FH c d).app a b h).f n).hom z)) =
    ((faceVirtual c.data d h).f 0).hom (castX (relV c.data X h) e z) := by
  simp only [FH, faceHom, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [cancel_shift]
  have he : n - (a.codim : ℤ) = n - -1 - ((faceStratum c.F.X d a).codim : ℤ) :=
    e.trans e'.symm
  change ((relV c.data T (faceStratum_mono c.F.X d h)).XIsoOfEq e').hom.hom
    (((relV c.data T (faceStratum_mono c.F.X d h)).XIsoOfEq he).hom.hom
      (((faceVirtual c.data d h).f _).hom z)) = _
  rw [cast_cast, castX_hom_f]

private theorem move_face {R : Type} [CommRing R] {B C D E F : ComplexOf R} {k : ℤ}
    (u : B ⟶ C) (v : D ⟶ E) (f : B ⟶ shiftCx (-1) D) (g : C ⟶ shiftCx (-1) E)
    (h : u ≫ g = f ≫ AugmentedFlow.shiftMap v (-1))
    (φ : D ⟶ shiftCx k F) (ψ : E ⟶ shiftCx k F) (hv : v ≫ ψ = φ)
    {n : ℤ} (e : n - -1 - k = 0) (z : B.X n) :
    localMap φ e ((f.f n).hom z) = localMap ψ e ((g.f n).hom ((u.f n).hom z)) := by
  have he : (g.f n).hom ((u.f n).hom z) =
      (v.f (n - -1)).hom ((f.f n).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) z
  rw [he, localMap_comp, hv]

private theorem read_face_d {R : Type} [CommRing R] {B C D : ComplexOf R}
    {i n k : ℤ} (g : B ⟶ shiftCx (-1) C) (φ : C ⟶ shiftCx k D)
    (e : n - -1 - k = 0) (hi : i - -1 - k = -1) (z : B.X i) :
    localMap φ e ((g.f n).hom ((B.d i n).hom z)) = 0 := by
  have he : (g.f n).hom ((B.d i n).hom z) =
      (C.d (i - -1) (n - -1)).hom ((g.f i).hom z) :=
    (ConcreteCategory.congr_hom (g.comm i n) z).symm
  rw [he]
  exact localMap_d φ e _ hi _

private theorem read_face_zero {R : Type} [CommRing R] {B C D E F : ComplexOf R} {k : ℤ}
    (u : B ⟶ C) (v : D ⟶ E) (f : B ⟶ shiftCx (-1) D) (g : C ⟶ shiftCx (-1) E)
    (h : u ≫ g = f ≫ AugmentedFlow.shiftMap v (-1))
    (ψ : E ⟶ shiftCx k F) (hv : v ≫ ψ = 0)
    {n : ℤ} (e : n - -1 - k = 0) (z : B.X n) :
    localMap ψ e ((g.f n).hom ((u.f n).hom z)) = 0 := by
  have he : (g.f n).hom ((u.f n).hom z) =
      (v.f (n - -1)).hom ((f.f n).hom z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) z
  rw [he]
  exact localMap_vanish ψ e v hv _

theorem readFace_apply (h : a ≤ b) (x : Pt c T (faceStratum c.F.X d a))
    {n : ℤ} (e : n - (a.codim : ℤ) = 0) (z : (relTerm c.data X h).X n) :
    readFace c d h x e z =
      readout c T x (((faceVirtual c.data d (le_refl a)).f 0).hom
        (((extendMap c.data X (le_refl a) h).f 0).hom (castX (relV c.data X h) e z))) := by
  have ha : (faceStratum c.F.X d a).codim ≠ 0 := by
    rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega
  let l := faceStratum_mono c.F.X d h
  have H := (FH c d).naturality h (le_refl a) (le_refl a) h
  have H' : AugmentedFlow.shiftMap (extendMap c.data X (le_refl a) h) (a.codim : ℤ) ≫
        (FH c d).app a a le_rfl =
      (FH c d).app a b h ≫ AugmentedFlow.shiftMap
        (bdMap c.data T l (le_refl _) (le_refl _) l) (-1) := by
    change relMap c.data X h (le_refl a) (le_refl a) h ≫ _ = _ at H
    rw [relMap, pushMap_self] at H
    erw [Category.comp_id] at H
    exact H
  let e' : n - -1 - ((faceStratum c.F.X d a).codim : ℤ) = 0 := by
    rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega
  let φ := evalAt c T (le_refl (faceStratum c.F.X d a)) (fun e => ha e.1) x
  let v := bdMap c.data T l (le_refl _) (le_refl _) l
  let m := extendMap c.data X (le_refl a) h
  refine Eq.trans (move_face (AugmentedFlow.shiftMap m (a.codim : ℤ)) v
    ((FH c d).app a b h) ((FH c d).app a a le_rfl) H'
    (evalAt c T l (fun e => ha e.1) x) φ (evalAt_right c T l (le_refl _) l ha x) e' z) ?_
  let z' := ((AugmentedFlow.shiftMap m (a.codim : ℤ)).f n).hom z
  refine Eq.trans (evalAt_apply c T (le_refl (faceStratum c.F.X d a)) (fun h => ha h.1) x
    (n := n - -1) e' ((((FH c d).app a a le_rfl).f n).hom z')) ?_
  rw [(c.coh T).extend_self]
  refine congrArg (readout c T x) ?_
  refine Eq.trans (fh_apply c d (le_refl a) n e' e z') ?_
  exact congrArg ((faceVirtual c.data d (le_refl a)).f 0).hom (castX_hom_f m e z)

theorem readFace_exact (σ : BarFlag (c.F.X.Strata X) p) (hc : (σ 0).codim = p)
    (x : Pt c T (faceStratum c.F.X d (σ 0)))
    (hx : (c.subB.atlas T (faceStratum c.F.X d (σ 0))).baseStrata.level x.val =
      ⟨faceStratum c.F.X d (σ 0), le_refl _⟩)
    (r : (augRel (c.coh X)).X (-1)) :
    onFlag c T (lifted c d σ) (lift_codim c d σ hc) x
      (((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom
        (((augRel (c.coh X)).d (-1) 0).hom r)) = 0 := by
  let h := σ.monotone (Fin.zero_le (Fin.last p))
  let n : ℤ := -1 + 1 + (p : ℤ)
  let e : n - ((σ 0).codim:ℤ) = 0 := by dsimp [n]; omega
  let φ := evalAt c T (faceStratum_mono c.F.X d h)
    (not_isTopPair_face (D := c.F.toFlowCategoryDiagram) d (σ 0) (σ (Fin.last p))) x
  let ef : n - -1 - ((faceStratum c.F.X d (σ 0)).codim:ℤ) = 0 := by
    dsimp [n]; rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega
  let g := (FH c d).app (σ 0) (σ (Fin.last p)) h
  rw [onFlag_face c d σ hc x]
  have hD : ((augRel (c.coh X)).d (-1) 0).hom r = flagD (relDiag (c.coh X)) (-1) r := by
    change ((totalDiagram (relDiag (c.coh X))).d (-1) (-1+1)).hom r = _
    erw [totalDiagram_d]
    rfl
  rw [hD]
  suffices main : readFace c d h x e (flagComp (relDiag (c.coh X)) (-1+1) p σ
      (flagD (relDiag (c.coh X)) (-1) r)) = 0 by
    simpa only [neg_add_cancel] using main
  refine flagComp_flagD_eq_zero (G := relDiag (c.coh X)) (-1) p σ
    (readFace c d h x e) ?_ (coface_zero c σ hc) ?_ r
  · intro y
    let i : ℤ := -1 + (p : ℤ)
    exact read_face_d (i := i) g φ ef
      (by dsimp [i]; rw [codim_faceStratum (D := c.F.toFlowCategoryDiagram)]; omega) y
  · intro τ l r' hτ z
    have hl := first_lt σ hτ
    let i := τ.monotone (Fin.zero_le (Fin.last (p+1)))
    let f := (FH c d).app (τ 0) (τ (Fin.last (p+1))) i
    let L := faceStratum_mono c.F.X d l
    let R := faceStratum_mono c.F.X d r'
    let b := bdMap c.data T (faceStratum_mono c.F.X d i) (faceStratum_mono c.F.X d h) L R
    exact read_face_zero (relMap c.data X i h l r') b f g ((FH c d).naturality i h l r')
      φ (bdMap_evalAt c T _ _ L R
      ((faceStratum_strictMono (D := c.F.toFlowCategoryDiagram) d) hl).ne (not_isTopPair_face (D := c.F.toFlowCategoryDiagram) d _ _)
      (not_isTopPair_face (D := c.F.toFlowCategoryDiagram) d _ _) x hx) ef z

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (evalAt residuePoint compVal0)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

variable (c : GeomContext) {T X : FlowTriple c.P}

abbrev laws (t : FlowTriple c.P) (s : c.F.X.Strata t) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
    _ _ _ (closedA c.data t (le_refl s)) c.R

theorem normalized (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (μ : (augBd (c.coh t)).X 1) (y : (augRel (c.coh t)).X 0)
    (hb : c.IsBasicClass t h μ y) (κ : flagSum (c.below t h) (0+1))
    (hκ : c.incl t h (0+1) κ = μ) :
    ∃ u W, ConeValueHyp c t h u W ∧
      ∃ (b : flagSum (bdDiag (c.coh t)) 0) (r : (augRel (c.coh t)).X (-1)),
      BetaEq c t h W b κ ∧
      y = (((relTop (c.coh t) (c.top t h) (c.codim_top t h)).f 0).hom
          (((HA.cone (c.vArrow t h)).iCycles 0).hom W).2 -
        ((augArrow (c.coh t)).f 0).hom b) - ((augRel (c.coh t)).d (-1) 0).hom r := by
  obtain ⟨u,W,hW,b,r,hb',hy⟩ := beta_of_basic c h μ y hb κ 0
    (by rw [map_zero, add_zero]; exact hκ.symm)
  rw [add_zero] at hb'
  refine ⟨u,W,hW,b,r,hb',?_⟩
  rw [hy]
  abel

theorem point_to_exact (t : FlowTriple c.P) (h : c.F.X.Supp t)
    {p : ℕ} (σ : BarFlag {a : c.F.X.Strata t // a ≠ c.top t h} p)
    (hc : (σ 0).val.codim = p+1) (x : Pt c t (σ 0).val)
    (κ : flagSum (c.below t h) (0+1))
    (hz : onFlag c t (pushFlag _ (belowTop (c.top t h)).strictMono σ) hc x
      (c.incl t h (0+1) κ) = 0) :
    ∃ y : (stalk c t x).X (-1),
      ((restriction c t x).f 0).hom
        (((extendMap c.data t (le_refl (σ 0).val)
          (show (σ 0).val ≤ (σ (Fin.last p)).val from σ.monotone (Fin.zero_le _))).f 0).hom
          (compVal0 c t h σ hc κ)) = ((stalk c t x).d (-1) 0).hom y := by
  apply (π_zero_iff (stalk c t x) _).mp
  unfold onFlag at hz
  rw [LinearMap.comp_apply, evalAt_apply] at hz
  unfold GeomContext.incl at hz
  erw [flagComp_inclSum (bdDiag (c.coh t)) (belowTop (c.top t h)) (0+1) p σ κ] at hz
  exact hz

-- The following construction uses the corner theorem through its upstream interface.
theorem source_value (hCV : CornerValueStatement) (h : c.F.X.Supp X)
    (u : GA.NormalProductLaws (closedA c.data X (le_refl (c.top X h))) c.R)
    (W : (HA.cone (c.vArrow X h)).cycles 0)
    (hv : ConeValueHyp c X h u W)
    (b : flagSum (bdDiag (c.coh X)) 0) (κ : flagSum (c.below X h) (0+1))
    (hβ : BetaEq c X h W b κ)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p)
    (hσ : σ (Fin.last p) = c.top X h) (hc : (σ 0).codim = p)
    (x : Pt c X (σ 0)) (hx : (c.subB.atlas X (σ 0)).baseStrata.level x.val = ⟨σ 0,le_refl _⟩) :
    ∃ u0, atValue c X (σ 0) x u0
      ((-cornerSign c X p) • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c X h p σ hσ x.val))
      (relRead c X σ hc
        (((relTop (c.coh X) (c.top X h) (c.codim_top X h)).f 0).hom
          (((HA.cone (c.vArrow X h)).iCycles 0).hom W).2 - ((augArrow (c.coh X)).f 0).hom b)) := by
  by_cases hp : 1 ≤ p
  · let u0 := laws c X (σ 0)
    refine ⟨u0,?_⟩
    rw [relRead_pos c X h σ hc hp]
    have h0 : atValue c X (σ 0) x u0
        (cornerSign c X p • ((1 : c.R) ⊗ₜ[ℤ] cornerSection c X h p σ hσ x.val))
        (((extendMap c.data X (le_refl (σ 0)) (σ.monotone (Fin.zero_le (Fin.last p)))).f 0).hom
          (cornerComponent c X p hp σ hc b)) :=
      hCV c X h u W hv b κ hβ p hp σ hσ hc x hx u0
    simpa only [neg_one_smul, neg_zsmul, one_zsmul, one_smul] using
      atValue_scale c X _ x u0 (-1) (by decide) h0
  · have hp0 : p = 0 := by omega
    subst p
    obtain rfl : σ = vertexFlag (c.top X h) := by
      exact DFunLike.ext _ _ fun i => by rw [show i = Fin.last 0 by omega]; exact hσ
    refine ⟨u,?_⟩
    have key := value_at_vertex c X h u W hv x hx b

    have hsign : -cornerSign c X 0 = ((X.vdim.negOnePow : ℤˣ) : ℤ) := by
      simp [cornerSign]
    rw [hsign]
    exact key

end ImplicitAtlas.Full.FA.AugBoundaryFace
end

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.FA.AugBoundaryFace
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum (residuePoint)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 4000

variable (c : GeomContext) {T X : FlowTriple c.P}

theorem face_term (d : FaceDatum T X) {p : ℕ} (σ : BarFlag (c.F.X.Strata X) p)
    (hc : (σ 0).codim = p) (x : Pt c T (faceStratum c.F.X d (σ 0)))
    (hx : (c.subB.atlas T (faceStratum c.F.X d (σ 0))).baseStrata.level x.val =
      ⟨faceStratum c.F.X d (σ 0),le_refl _⟩)
    (y : (augRel (c.coh X)).X 0) (r : (augRel (c.coh X)).X (-1)) :
    onFlag c T (lifted c d σ) (lift_codim c d σ hc) x
      (((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom
        (y - ((augRel (c.coh X)).d (-1) 0).hom r)) =
      readout c T x (((faceVirtual c.data d (le_refl (σ 0))).f 0).hom (relRead c X σ hc y)) := by
  rw [map_sub, map_sub, readFace_exact c d σ hc x hx r, sub_zero, onFlag_face c d σ hc x y, readFace_apply]
  refine congrArg (readout c T x) ?_
  refine congrArg ((faceVirtual c.data d (le_refl (σ 0))).f 0).hom ?_
  unfold relRead
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  rfl

def imageFace (d : FaceDatum T X) (y : (augRel (c.coh X)).X 0) : flagSum (bdDiag (c.coh T)) (0+1) :=
  ((faceMap (c.faces d).face (c.coh X) (c.coh T)).f 0).hom y

theorem on_lifted (hCV : CornerValueStatement)
    (d : FaceDatum T X) (hT : c.F.X.Supp T) (hX : c.F.X.Supp X)
    (μ₀ : (augBd (c.coh T)).X 1) (x₀ : (augRel (c.coh T)).X 0)
    (h₀ : c.IsBasicClass T hT μ₀ x₀)
    (μX : (augBd (c.coh X)).X 1) (xX : (augRel (c.coh X)).X 0)
    (h₁ : c.IsBasicClass X hX μX xX)
    (ν : flagSum (c.below X hX) (0 + 1)) (hν : c.incl X hX (0 + 1) ν = μX)
    (κ₀ : flagSum (c.below T hT) (0 + 1))
    (w : flagSum (bdDiag (c.coh T)) 0)
    (hw : (μ₀ : flagSum (bdDiag (c.coh T)) (0 + 1)) =
      c.incl T hT (0 + 1) κ₀ + flagD (bdDiag (c.coh T)) 0 w)
    (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p) (hσ : σ (Fin.last p) = c.top X hX)
    (hc : (σ 0).codim = p) (x : Pt c T (faceStratum c.F.X d (σ 0)))
    (hx : (c.subB.atlas T (faceStratum c.F.X d (σ 0))).baseStrata.level x.val =
      ⟨faceStratum c.F.X d (σ 0),le_refl _⟩) :
    onFlag c T (lifted c d σ) (lift_codim c d σ hc) x
      (c.incl T hT (0 + 1) κ₀ + SystemLift.eps T d.k.val •
        imageFace c d xX) = 0 := by
  obtain ⟨uT,WT,hWT,bT,_,hβT,_⟩ := beta_of_basic c hT μ₀ x₀ h₀ κ₀ w hw
  obtain ⟨uX,WX,hWX,bX,r,hβX,hy⟩ := normalized c X hX μX xX h₁ ν hν
  obtain ⟨xX',hxX,he⟩ := point_lift c d (σ 0) x hx
  obtain ⟨u,hu⟩ := source_value c hCV hX uX WX hWX bX ν hβX p σ hσ hc xX' hxX
  let σ' := lifted c d σ
  have hcod := lift_codim c d σ hc
  have hl : σ' (Fin.last p) ≠ c.top T hT := by
    intro h'
    have h0 : (σ' (Fin.last p)).codim = (σ (Fin.last p)).codim + 1 :=
      codim_faceStratum (D := c.F.toFlowCategoryDiagram) d _
    rw [h', c.codim_top] at h0
    omega
  let τ := snocFlag σ' (c.top T hT) (lt_of_le_of_ne (FModule.Strata.le_top c.F.X T hT _) hl)
  have hτ : τ (Fin.last (p+1)) = c.top T hT := snocFlag_last _ _ _
  have hface : ∀ i : Fin (p+1), τ i.castSucc = faceStratum c.F.X d (σ i) :=
    snocFlag_cast _ _ _
  let u' := laws c T (faceStratum c.F.X d (σ 0))
  let v := cornerSection c T hT (p+1) τ hτ x.val
  let y' := ((extendMap c.data T (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last (p+1))))).f 0).hom
    (cornerComponent c T (p+1) (by omega) τ hcod (bT+w))
  have hvalue : atValue c T (faceStratum c.F.X d (σ 0)) x u'
      (cornerSign c T (p+1) • ((1:c.R) ⊗ₜ[ℤ] v)) y' :=
    hCV c T hT uT WT hWT (bT+w) κ₀ hβT (p+1) (by omega) τ hτ hcod x hx u'
  rw [map_add, map_zsmul, beta_readout c T hT σ' hcod hl x hx WT (bT+w) κ₀ hβT,
    hy]
  unfold imageFace
  rw [face_term c d σ hc x hx]
  exact point_compare c d hT hX p σ hσ hc τ hτ hface xX' hxX x hx he x.val rfl
    v HEq.rfl u u' _ _ hu hvalue

/-- The reduction of the face calculation to the geometric corner-value theorem. -/
theorem from_corner (hCV : CornerValueStatement) : FaceResidueStatement := by
  intro c T X d hT hX μ₀ x₀ h₀ μX xX h₁ ν hν κ₀ hκ w hw f hf hs
  let s : {a : c.F.X.Strata T // a ≠ c.top T hT} := ⟨faceStratum c.F.X d (c.top X hX), hs⟩
  have hs1 : s.1.codim = 1 :=
    (codim_faceStratum (D := c.F.toFlowCategoryDiagram) d (c.top X hX)).trans
      (congrArg (·+1) (c.codim_top X hX))
  refine residuePoint c T hT s hs1 _
    (faceClosed c d hT hX μ₀ x₀ h₀ μX xX h₁ ν hν κ₀ hκ w hw f hf hs) ?_
  intro p σ hσ hc x hx
  apply point_to_exact c T hT σ hc x
  rw [map_add, map_zsmul, hf]
  let τ := pushFlag _ (belowTop (c.top T hT)).strictMono σ
  have hτ : τ (Fin.last p) = faceStratum c.F.X d (c.top X hX) := congrArg Subtype.val hσ
  obtain ⟨ρ,hρ,hcρ,hfρ⟩ := liftFaceFlag c d hX τ hτ hc
  have hk : ∀ (γ : BarFlag (c.F.X.Strata T) p), lifted c d ρ = γ →
      ∀ (h : (γ 0).codim = p+1) (z : Pt c T (γ 0)),
      (c.subB.atlas T (γ 0)).baseStrata.level z.val = ⟨γ 0,le_refl _⟩ →
      onFlag c T γ h z (c.incl T hT (0+1) κ₀ + SystemLift.eps T d.k.val •
        imageFace c d xX) = 0 := by
    rintro _ rfl _ z hz
    exact on_lifted c hCV d hT hX μ₀ x₀ h₀ μX xX h₁ ν hν κ₀ w hw p ρ hρ hcρ z hz
  exact hk τ hfρ hc x hx

end ImplicitAtlas.Full.FA.AugBoundaryFace
end
