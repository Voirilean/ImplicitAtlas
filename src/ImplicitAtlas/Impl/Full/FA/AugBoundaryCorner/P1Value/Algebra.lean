import ImplicitAtlas.Specs.Full.FA.AugCornerValueParts
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value.FaceStep

/-!
# Algebraic projection of `BetaEq` for `p = 1`

Projecting `BetaEq` onto `(p = 0, vertexFlag top)` and `(p = 1, τ)` and restricting to `pointK x1`
and `pointK x0` respectively:
1. All chains `σ` not containing `τ 0` vanish upon restriction because their support misses `x`.
2. At `(p = 1, τ)` this shows that the restriction of `cornerComponent` to `pointK x0` is a cycle `zl`.
3. At `(p = 0, vertexFlag top)` this produces a cone cycle `Wx0` cohomologous to `res_{pointK x1} W`
   whose boundary component is `(-1) • pushTot (res_{pointK x0} (cornerComponent ...))`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.ResolutionPinning
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValueParts
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

/-! ### Vanishing of `virtualRel` over the empty compactum -/

section EmptySupport

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

private theorem singularPair_univ_subsingleton {U : Type} [TopologicalSpace U] (n : ℕ) :
    Subsingleton ((HA.singularPair R (Set.univ : Set U)).X n) := by
  let inv : (HA.singularFunctor R).obj (TopCat.of U) ⟶
      (HA.singularFunctor R).obj (TopCat.of ↥(Set.univ : Set U)) :=
    (HA.singularFunctor R).map (X := TopCat.of U) (Y := TopCat.of ↥(Set.univ : Set U))
      (⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩ : C(U, ↥(Set.univ : Set U)))
  have h1 : inv ≫ HA.subspaceChain R (Set.univ : Set U) = 𝟙 _ := by
    unfold inv HA.subspaceChain
    rw [← (HA.singularFunctor R).map_comp]
    exact (HA.singularFunctor R).map_id (TopCat.of U)
  have hπ : HA.singularPairProj R (Set.univ : Set U) = 0 := by
    rw [← Category.id_comp (HA.singularPairProj R (Set.univ : Set U)), ← h1, Category.assoc]
    unfold HA.singularPairProj
    rw [cokernel.condition, comp_zero]
  have hid : 𝟙 (HA.singularPair R (Set.univ : Set U)) = 0 := by
    rw [← cancel_epi (HA.singularPairProj R (Set.univ : Set U)), hπ, zero_comp, zero_comp]
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ x : (HA.singularPair R (Set.univ : Set U)).X n, x = 0 := fun x => by
    have := ConcreteCategory.congr_hom (congrArg (fun f => f.f n) hid) x
    simpa using this
  rw [h0 a, h0 b]

private theorem supp_empty (I J : Finset ι) :
    supp A I J ⟨∅, isCompact_empty⟩ = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, hx, _⟩
  exact hx

private theorem twistedChains_empty_subsingleton (I J : Finset ι) (n : ℕ) :
    Subsingleton ((twistedChains A R I J ⟨∅, isCompact_empty⟩).X n) := by
  have he : (supp A I J ⟨∅, isCompact_empty⟩)ᶜ = Set.univ := by
    rw [supp_empty, Set.compl_empty]
  have hs : Subsingleton ((HA.singularPair R (supp A I J ⟨∅, isCompact_empty⟩)ᶜ).X n) := by
    rw [he]
    exact singularPair_univ_subsingleton R n
  have ht : Subsingleton (((HA.singularPair R (supp A I J ⟨∅, isCompact_empty⟩)ᶜ).X n) ⊗[R]
      Module.Dual R (GA.ObsLine A.lab Finset.univ R)) := by
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ t : ((HA.singularPair R (supp A I J ⟨∅, isCompact_empty⟩)ᶜ).X n) ⊗[R]
        Module.Dual R (GA.ObsLine A.lab Finset.univ R), t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul u v => rw [hs.elim u 0, TensorProduct.zero_tmul]
      | add u v hu hv => rw [hu, hv, add_zero]
    rw [h0 a, h0 b]
  refine ⟨fun a b => Subtype.ext (ht.elim a.val b.val)⟩

private theorem partialRel_empty_subsingleton (I J : Finset ι) (m : ℤ) :
    Subsingleton (((partialRel A R I J).obj ⟨∅, isCompact_empty⟩).X m) := by
  change Subsingleton (((twistedChains A R I J ⟨∅, isCompact_empty⟩).extend
    (chainIndex (chainShift A))).X m)
  rcases Classical.em (∃ n : ℕ, (chainIndex (chainShift A)).f n = m) with ⟨n, hn⟩ | hm
  · haveI := twistedChains_empty_subsingleton A R I J n
    let e := (twistedChains A R I J ⟨∅, isCompact_empty⟩).extendXIso (chainIndex (chainShift A)) hn
    refine ⟨fun a b => ?_⟩
    have := Subsingleton.elim (e.hom.hom a) (e.hom.hom b)
    have h1 := congrArg e.inv.hom this
    have h2 : ∀ x, e.inv.hom (e.hom.hom x) = x := fun x => by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] using h
    rw [h2, h2] at h1
    exact h1
  · have hz : IsZero (((twistedChains A R I J ⟨∅, isCompact_empty⟩).extend
        (chainIndex (chainShift A))).X m) :=
      HomologicalComplex.isZero_extend_X _ _ m (fun n hn => hm ⟨n, hn⟩)
    have h0 : ∀ x : ((twistedChains A R I J ⟨∅, isCompact_empty⟩).extend
        (chainIndex (chainShift A))).X m, x = 0 := fun x => by
      have h := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x
      simpa using h
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

theorem rel_empty_subsingleton (q : ℤ) :
    Subsingleton (((virtualRel A R h).obj ⟨∅, isCompact_empty⟩).X q) := by
  have hx : ∀ (p : ℕ) (σ : HA.BarFlag (Finset ι) p),
      Subsingleton ((HA.flagValue (relDiagram A R h ⟨∅, isCompact_empty⟩) σ).X (q + (p : ℤ))) :=
    fun p σ => partialRel_empty_subsingleton A R (σ 0) (σ (Fin.last p)) (q + p)
  change Subsingleton (HA.flagSum (relDiagram A R h ⟨∅, isCompact_empty⟩) q)
  exact ⟨fun x y => DFinsupp.ext fun p => DFinsupp.ext fun σ => (hx p σ).elim _ _⟩

end EmptySupport

/-! ### Generic DirectSum component lemmas for `flagD` and `inclSum` -/

section FlagComponents

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] (F : HA.Diagram R S)

private abbrev compCol (q : ℤ) (p : ℕ) :
    HA.flagSum F q →ₗ[R] HA.flagColumn F p (q + (p : ℤ)) :=
  DirectSum.component R ℕ (fun k => HA.flagColumn F k (q + (k : ℤ))) p

private abbrev compFlag (p : ℕ) (m : ℤ) (τ : HA.BarFlag S p) :
    HA.flagColumn F p m →ₗ[R] ↥((HA.flagValue F τ).X m) :=
  DirectSum.component R (HA.BarFlag S p) (fun σ => ↥((HA.flagValue F σ).X m)) τ

private abbrev compAt (q : ℤ) (p : ℕ) (τ : HA.BarFlag S p) :
    HA.flagSum F q →ₗ[R] ↥((HA.flagValue F τ).X (q + (p : ℤ))) :=
  (compFlag F p (q + (p : ℤ)) τ).comp (compCol F q p)

private theorem compCol_flagSumIn_same (q : ℤ) (p : ℕ) (x : HA.flagColumn F p (q + (p : ℤ))) :
    compCol F q p (HA.flagSumIn F p q x) = x := by
  unfold compCol HA.flagSumIn
  rw [DirectSum.component.of, dif_pos rfl]

private theorem compCol_flagSumIn_ne (q : ℤ) {p p' : ℕ} (hne : p' ≠ p)
    (x : HA.flagColumn F p' (q + (p' : ℤ))) :
    compCol F q p (HA.flagSumIn F p' q x) = 0 := by
  unfold compCol HA.flagSumIn
  rw [DirectSum.component.of, dif_neg hne]

private theorem compFlag_flagIn_same (p : ℕ) (m : ℤ) (τ : HA.BarFlag S p)
    (x : (HA.flagValue F τ).X m) :
    compFlag F p m τ (HA.flagIn F p m τ x) = x := by
  unfold compFlag HA.flagIn
  rw [DirectSum.component.of, dif_pos rfl]

private theorem compFlag_flagIn_ne (p : ℕ) (m : ℤ) {τ σ : HA.BarFlag S p} (hne : σ ≠ τ)
    (x : (HA.flagValue F σ).X m) :
    compFlag F p m τ (HA.flagIn F p m σ x) = 0 := by
  unfold compFlag HA.flagIn
  rw [DirectSum.component.of, dif_neg hne]

private theorem compAt_flagVer (q : ℤ) (p : ℕ) (τ : HA.BarFlag S p) (β : HA.flagSum F q) :
    compAt F (q + 1) p τ (HA.flagVer F q β) =
      ((-1 : R) ^ p) • ((HA.flagValue F τ).d (q + (p : ℤ)) (q + 1 + (p : ℤ))).hom
        (compAt F q p τ β) := by
  have key : (compAt F (q + 1) p τ).comp (HA.flagVer F q) =
      (((-1 : R) ^ p) • ((HA.flagValue F τ).d (q + (p : ℤ)) (q + 1 + (p : ℤ))).hom).comp
        (compAt F q p τ) := by
    refine DirectSum.linearMap_ext R fun r => DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    change compAt F (q + 1) p τ (HA.flagVer F q (HA.flagSumIn F r q (HA.flagIn F r _ σ y))) =
      ((-1 : R) ^ p) • ((HA.flagValue F τ).d _ _).hom
        (compAt F q p τ (HA.flagSumIn F r q (HA.flagIn F r _ σ y)))
    unfold HA.flagVer HA.flagVerComp
    conv_lhs =>
      rw [show HA.flagSumIn F r q (HA.flagIn F r _ σ y) =
        DirectSum.lof R ℕ (fun k => HA.flagColumn F k (q + (k : ℤ))) r (HA.flagIn F r _ σ y) from rfl,
        DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, HA.flagInternal_in, map_smul]
    by_cases hr : r = p
    · subst hr
      simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_same]
      by_cases hσ : σ = τ
      · subst hσ
        simp only [compFlag_flagIn_same]
      · simp only [compFlag_flagIn_ne F r _ hσ, map_zero, smul_zero]
    · simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_ne F _ hr, map_zero, smul_zero]
  exact LinearMap.congr_fun key β

private theorem flagHStep_in (p : ℕ) {a b : ℤ} (e : a = b) (σ : HA.BarFlag S (p + 1))
    (y : (HA.flagValue F σ).X a) :
    HA.flagHStep F p e (HA.flagIn F (p + 1) a σ y) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
        HA.flagIn F p b (HA.flagFace σ i)
          (((HA.flagFaceMap F σ i).f b).hom
            (((HA.flagValue F σ).XIsoOfEq e).hom.hom y)) := by
  subst e
  simpa using HA.flagHorizontal_in F p a σ y

private theorem compFlag_flagIn_eq (p : ℕ) (q : ℤ) {σ τ : HA.BarFlag S p} (h : σ = τ)
    (x : (HA.flagValue F σ).X q) :
    compFlag F p q τ (HA.flagIn F p q σ x) =
      (eqToHom (congrArg (fun η => (HA.flagValue F η).X q) h)).hom x := by
  subst h
  rw [compFlag_flagIn_same]
  rfl

private theorem compAt_flagHor (q : ℤ) (p : ℕ) (τ : HA.BarFlag S p) (β : HA.flagSum F q) :
    compAt F (q + 1) p τ (HA.flagHor F q β) =
      compFlag F p (q + 1 + (p : ℤ)) τ
        (HA.flagHStep F p (HA.flag_succ_eq q p) (compCol F q (p + 1) β)) := by
  have key : (compAt F (q + 1) p τ).comp (HA.flagHor F q) =
      ((compFlag F p (q + 1 + (p : ℤ)) τ).comp (HA.flagHStep F p (HA.flag_succ_eq q p))).comp
        (compCol F q (p + 1)) := by
    refine DirectSum.linearMap_ext R fun r => LinearMap.ext fun x => ?_
    change compAt F (q + 1) p τ (HA.flagHor F q (HA.flagSumIn F r q x)) =
      compFlag F p _ τ (HA.flagHStep F p (HA.flag_succ_eq q p)
        (compCol F q (p + 1) (HA.flagSumIn F r q x)))
    unfold HA.flagHor
    conv_lhs =>
      rw [show HA.flagSumIn F r q x =
        DirectSum.lof R ℕ (fun k => HA.flagColumn F k (q + (k : ℤ))) r x from rfl,
        DirectSum.toModule_lof]
    cases r with
    | zero =>
      simp only [HA.flagHorComp, LinearMap.zero_apply, map_zero,
        compCol_flagSumIn_ne F q (Nat.zero_ne_add_one p)]
    | succ r =>
      simp only [HA.flagHorComp, LinearMap.comp_apply]
      by_cases hr : r = p
      · subst hr
        simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_same]
      · have hne : r + 1 ≠ p + 1 := fun h => hr (Nat.succ.inj h)
        simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_ne F (q + 1) hr,
          compCol_flagSumIn_ne F q hne, map_zero]
  exact LinearMap.congr_fun key β

private theorem compAt_inclSum_zero {T : Type} [PartialOrder T] [Fintype T] (e : T ↪o S)
    (q : ℤ) (p : ℕ) (τ : HA.BarFlag S p) (hno : ∀ σ : HA.BarFlag T p, σ.trans e ≠ τ)
    (κ : HA.flagSum (restrictDiagram F e) q) :
    compAt F q p τ (inclSum F e q κ) = 0 := by
  have key : (compAt F q p τ).comp (inclSum F e q) = 0 := by
    refine DirectSum.linearMap_ext R fun r => DirectSum.linearMap_ext R fun σ => LinearMap.ext fun y => ?_
    change compAt F q p τ (inclSum F e q (HA.flagSumIn _ r q (HA.flagIn _ r _ σ y))) = 0
    unfold inclSum
    rw [show HA.flagSumIn (restrictDiagram F e) r q (HA.flagIn _ r _ σ y) =
      DirectSum.lof R ℕ (fun k => HA.flagColumn (restrictDiagram F e) k (q + (k : ℤ))) r
        (HA.flagIn _ r _ σ y) from rfl]
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply]
    rw [show HA.flagIn (restrictDiagram F e) r (q + (r : ℤ)) σ y =
      DirectSum.lof R (HA.BarFlag T r) (fun σ' => ↥((HA.flagValue (restrictDiagram F e) σ').X (q + (r : ℤ)))) σ y from rfl]
    rw [DirectSum.toModule_lof]
    by_cases hr : r = p
    · subst hr
      simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_same]
      exact compFlag_flagIn_ne F r _ (hno σ) y
    · simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_ne F q hr, map_zero]
  exact LinearMap.congr_fun key κ

end FlagComponents

/-! ### Projection of `BetaEq` for `p = 1` -/

section P1Algebra

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
  (W : (HA.cone (c.vArrow t h)).cycles 0)
  (β : HA.flagSum (bdDiag (c.coh t)) 0) (κ : HA.flagSum (c.below t h) (0 + 1))

private theorem strata_le_top (a : c.F.X.Strata t) : a ≤ c.top t h :=
  FModule.Strata.le_top c.F.X t h a

private theorem flagFace_ne_top_of_one (σ : HA.BarFlag (c.F.X.Strata t) 1) :
    HA.flagFace σ 1 ≠ HA.vertexFlag (c.top t h) := by
  intro heq
  have h0 : σ 0 = c.top t h := congrArg (fun f : HA.BarFlag _ 0 => f 0) heq
  have hlt : σ 0 < σ 1 := σ.strictMono (by decide : (0 : Fin 2) < 1)
  have hle : σ 1 ≤ c.top t h := strata_le_top c t h (σ 1)
  rw [h0] at hlt
  exact not_lt_of_ge hle hlt

private theorem bdFlag_eq_pushTot {a : c.F.X.Strata t} (hlt : a < c.top t h)
    (q q' : ℤ) (hq : q' = q + (a.codim : ℤ)) (y : (relV c.data t hlt.le).X q) :
    bdFlag c.data t hlt (le_refl (c.top t h)) (c.codim_top t h) q q' hq y =
      pushTot (c.subB.atlas t (c.top t h)) (c.data.valid t (c.top t h)) c.R
        (t := ⟨a, hlt.le⟩) (s := ⟨c.top t h, le_refl _⟩) hlt
        (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
        (a.codim : ℤ) (by
          rw [cornerAtlas_dim c t (c.top t h) (c.top t h) (le_refl _),
            cornerAtlas_dim c t (c.top t h) a hlt.le]
          unfold cornerDim
          rw [c.codim_top t h]
          push_cast; ring)
        (c.data.units t (c.top t h)) q q' hq y := rfl

private theorem pushOp_eq_relTot {a b : c.F.X.Strata t} (hab : a < b) (hbu : b ≤ c.top t h)
    (q q' : ℤ) (hq : q' = q + ((a.codim : ℤ) - (b.codim : ℤ)))
    (y : (relV c.data t (hab.le.trans hbu)).X q) :
    pushOp (c.subB.atlas t (c.top t h)) (c.data.valid t (c.top t h)) c.R
        (c.data.units t (c.top t h)) (fullSupport _)
        (s := ⟨a, hab.le.trans hbu⟩) (t := ⟨b, hbu⟩) hab.le
        ((a.codim : ℤ) - (b.codim : ℤ)) (codim_dim t hab.le hbu) q q' hq y =
      relTot (c.subB.atlas t (c.top t h)) (c.data.valid t (c.top t h)) c.R
        (t := ⟨a, hab.le.trans hbu⟩) (s := ⟨b, hbu⟩) hab
        (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
        ((a.codim : ℤ) - (b.codim : ℤ)) (codim_dim t hab.le hbu)
        (c.data.units t (c.top t h)) q q' hq y := rfl

private theorem relVEqTop {a b u : c.F.X.Strata t} (hb : b = u) (hab : a ≤ b) (hau : a ≤ u) :
    relV c.data t hab = relV c.data t hau := by
  subst hb
  rfl

/-- `cornerComponent` transported along `τ (Fin.last 1) = c.top t h` into `relV c.data t hle`. -/
def cornerComponentTop (τ : HA.BarFlag (c.F.X.Strata t) 1) (hτ : τ (Fin.last 1) = c.top t h)
    (hc : (τ 0).codim = 1) (hle : τ 0 ≤ c.top t h)
    (β : HA.flagSum (bdDiag (c.coh t)) 0) :
    (relV c.data t hle).X 0 :=
  ((eqToHom (relVEqTop c t hτ (τ.monotone (Fin.zero_le (Fin.last 1))) hle)).f 0).hom
    (cornerComponent c t 1 (le_refl 1) τ hc β)

theorem extendMap_cornerComponentTop (τ : HA.BarFlag (c.F.X.Strata t) 1)
    (hτ : τ (Fin.last 1) = c.top t h) (hc : (τ 0).codim = 1) (hle : τ 0 ≤ c.top t h)
    (β : HA.flagSum (bdDiag (c.coh t)) 0) :
    ((extendMap c.data t (le_refl (τ 0)) hle).f 0).hom
        (cornerComponentTop c t h τ hτ hc hle β) =
      ((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last 1)))).f 0).hom
        (cornerComponent c t 1 (le_refl 1) τ hc β) := by
  have hgen : ∀ (u : c.F.X.Strata t) (hu : τ (Fin.last 1) = u) (hle' : τ 0 ≤ u)
      (heq : relV c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) = relV c.data t hle'),
      ((extendMap c.data t (le_refl (τ 0)) hle').f 0).hom
          (((eqToHom heq).f 0).hom (cornerComponent c t 1 (le_refl 1) τ hc β)) =
        ((extendMap c.data t (le_refl (τ 0)) (τ.monotone (Fin.zero_le (Fin.last 1)))).f 0).hom
          (cornerComponent c t 1 (le_refl 1) τ hc β) := by
    rintro _ rfl _ _; rfl
  exact hgen (c.top t h) hτ hle _

private theorem cornerComponentTop_eq (τ : HA.BarFlag (c.F.X.Strata t) 1)
    (hτ : τ (Fin.last 1) = c.top t h) (hc : (τ 0).codim = 1) (hle : τ 0 ≤ c.top t h)
    (β : HA.flagSum (bdDiag (c.coh t)) 0)
    (hbd : bdTerm c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) = relTerm c.data t hle) :
    cornerComponentTop c t h τ hτ hc hle β =
      ((relV c.data t hle).XIsoOfEq
        (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
        (((eqToHom hbd).f (0 + (1 : ℕ))).hom (compAt (bdDiag (c.coh t)) 0 1 τ β)) := by
  have hgen : ∀ (u : c.F.X.Strata t) (hu : τ (Fin.last 1) = u) (hle' : τ 0 ≤ u)
      (heq : relV c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) = relV c.data t hle')
      (hbd' : bdTerm c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) = relTerm c.data t hle'),
      ((eqToHom heq).f 0).hom (cornerComponent c t 1 (le_refl 1) τ hc β) =
        ((relV c.data t hle').XIsoOfEq
          (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
          (((eqToHom hbd').f (0 + (1 : ℕ))).hom (compAt (bdDiag (c.coh t)) 0 1 τ β)) := by
    rintro _ rfl _ _ _; rfl
  exact hgen (c.top t h) hτ hle _ hbd

/-- Projecting `BetaEq` onto `(p = 1, τ)` and restricting to `pointK x0` gives a cycle `zl`. -/
theorem beta_eq_p1_closed (hβ : BetaEq c t h W β κ)
    (τ : HA.BarFlag (c.F.X.Strata t) 1) (hτ : τ (Fin.last 1) = c.top t h)
    (hc : (τ 0).codim = 1)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t (τ 0) (c.top t h))
    (x0 : ↥(closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨τ 0, hfi.1⟩))
    (hx0_lev : (c.subB.atlas t (c.top t h)).baseStrata.level x0.val = ⟨τ 0, hfi.1⟩) :
    ∃ zl : ((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t (c.top t h))).obj
        (pointK x0)).cycles 0,
      (((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t (c.top t h))).obj
          (pointK x0)).iCycles 0).hom zl =
        (((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t (c.top t h))).res
            (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
          (cornerComponentTop c t h τ hτ hc hfi.1 β) := by
  let top := c.top t h
  let F := bdDiag (c.coh t)
  have hnot_τ : ¬ IsTopPair (τ 0) (τ (Fin.last 1)) := fun H => by
    have := H.1; omega
  have hbd_eq : bdTerm c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) =
      relTerm c.data t hfi.1 := by
    rw [bdTerm_of_not c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) hnot_τ]
    unfold relTerm
    rw [relVEqTop c t hτ (τ.monotone (Fin.zero_le (Fin.last 1))) hfi.1]
  -- Apply `compAt F (0 + 1) 1 τ` to `hβ`
  have h1 := congrArg (compAt F (0 + 1) 1 τ) hβ
  have h_incl : compAt F (0 + 1) 1 τ (c.incl t h (0 + 1) κ) = 0 := by
    refine compAt_inclSum_zero F (belowTop top) (0 + 1) 1 τ (fun σ hσ => ?_) κ
    have hlast : (σ (Fin.last 1)).1 = top :=
      (congrArg (fun f : HA.BarFlag _ 1 => f (Fin.last 1)) hσ).trans hτ
    exact (σ (Fin.last 1)).2 hlast
  have h_top : compAt F (0 + 1) 1 τ
      (((bdTop (c.coh t) top (c.codim_top t h)).f 1).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1) = 0 := by
    change compAt F (0 + 1) 1 τ
      (HA.flagSumIn F 0 (0 + 1) (HA.flagIn F 0 ((0 + 1) + ((0 : ℕ) : ℤ)) (HA.vertexFlag top) _)) = 0
    simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_ne F (0 + 1) (by decide : (0 : ℕ) ≠ 1),
      map_zero]
  dsimp only [id_eq] at h1
  rw [h_incl, map_sub, map_neg, h_top, neg_zero, zero_sub,
    show HA.flagD F 0 β = HA.flagHor F 0 β + HA.flagVer F 0 β from rfl,
    map_add] at h1
  -- `h1` says: `compAt F (0 + 1) 1 τ (flagVer F 0 β) = - compAt F (0 + 1) 1 τ (flagHor F 0 β)`
  -- Now transfer from `(flagValue F τ).X (0 + 1 + 1)` to `(relV c.data t hfi.1).X 1`
  let toRel : (HA.flagValue F τ).X (0 + 1 + (1 : ℕ)) →ₗ[c.R] (relV c.data t hfi.1).X 1 :=
    (((relV c.data t hfi.1).XIsoOfEq (show (0 + 1 + (1 : ℕ) : ℤ) - ((τ 0).codim : ℤ) = 1 by omega)).hom.hom).comp
      (((eqToHom hbd_eq).f (0 + 1 + (1 : ℕ))).hom)
  let resX0 := ((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
    (fullSupport _) (pointK x0) (Set.subset_univ _))
  -- Compute `resX0.f 1 (toRel (compAt F (0 + 1) 1 τ (flagVer F 0 β)))`
  have hVer : (resX0.f 1).hom (toRel (compAt F (0 + 1) 1 τ (HA.flagVer F 0 β))) =
      -((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).obj (pointK x0)).d 0 1
        ((resX0.f 0).hom (cornerComponentTop c t h τ hτ hc hfi.1 β)) := by
    rw [compAt_flagVer F 0 1 τ β, pow_one, neg_one_smul, map_neg, map_neg]
    congr 1
    have hcomm := ConcreteCategory.congr_hom (resX0.comm 0 1)
      (cornerComponentTop c t h τ hτ hc hfi.1 β)
    refine Eq.trans ?_ hcomm.symm
    refine congrArg (resX0.f 1).hom ?_
    rw [cornerComponentTop_eq c t h τ hτ hc hfi.1 β hbd_eq]
    unfold toRel
    simp only [LinearMap.comp_apply]
    have hce := LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom ((eqToHom hbd_eq).comm (0 + (1 : ℕ)) (0 + 1 + (1 : ℕ))))
      (compAt F 0 1 τ β)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hce
    change ((relV c.data t hfi.1).XIsoOfEq _).hom.hom
        (((eqToHom hbd_eq).f (0 + 1 + (1 : ℕ))).hom
          (((bdTerm c.data t (τ.monotone (Fin.zero_le (Fin.last 1)))).d (0 + (1 : ℕ)) (0 + 1 + (1 : ℕ))).hom
            (compFlag F 1 (0 + (1 : ℕ)) τ (compCol F 0 1 β)))) = _
    rw [← hce]
    change ((relV c.data t hfi.1).XIsoOfEq _).hom.hom
        (((relV c.data t hfi.1).d ((0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ))
          ((0 + 1 + (1 : ℕ) : ℤ) - ((τ 0).codim : ℤ))).hom _) =
      ((relV c.data t hfi.1).d 0 1).hom (((relV c.data t hfi.1).XIsoOfEq _).hom.hom _)
    have hq0 : (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 := by omega
    have hq1 : (0 + 1 + (1 : ℕ) : ℤ) - ((τ 0).codim : ℤ) = 1 := by omega
    have hnat : ∀ (a b : ℤ) (ha : a = 0) (hb : b = 1) (z : (relV c.data t hfi.1).X a),
        ((relV c.data t hfi.1).XIsoOfEq hb).hom.hom (((relV c.data t hfi.1).d a b).hom z) =
          ((relV c.data t hfi.1).d 0 1).hom (((relV c.data t hfi.1).XIsoOfEq ha).hom.hom z) := by
      rintro a b rfl rfl z; rfl
    exact hnat _ _ hq0 hq1 _
  -- Compute `resX0.f 1 (toRel (compAt F (0 + 1) 1 τ (flagHor F 0 β))) = 0`
  have hHor : (resX0.f 1).hom (toRel (compAt F (0 + 1) 1 τ (HA.flagHor F 0 β))) = 0 := by
    rw [compAt_flagHor F 0 1 τ β]
    let L : HA.flagColumn F 2 (0 + (2 : ℕ)) →ₗ[c.R]
        ((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).obj (pointK x0)).X 1 :=
      (resX0.f 1).hom.comp (toRel.comp ((compFlag F 1 (0 + 1 + (1 : ℕ)) τ).comp
        (HA.flagHStep F 1 (HA.flag_succ_eq 0 1))))
    change L (compCol F 0 2 β) = 0
    have hL : L = 0 := by
      refine DirectSum.linearMap_ext c.R fun σ => LinearMap.ext fun y => ?_
      change (resX0.f 1).hom (toRel (compFlag F 1 _ τ
        (HA.flagHStep F 1 (HA.flag_succ_eq 0 1) (HA.flagIn F 2 _ σ y)))) = 0
      let y' : (HA.flagValue F σ).X (0 + 1 + (1 : ℕ)) :=
        ((HA.flagValue F σ).XIsoOfEq (HA.flag_succ_eq 0 1)).hom.hom y
      have hstep : HA.flagHStep F 1 (HA.flag_succ_eq 0 1) (HA.flagIn F 2 (0 + (2 : ℕ)) σ y) =
          ∑ i : Fin 3, ((-1 : c.R) ^ i.val) •
            HA.flagIn F 1 (0 + 1 + (1 : ℕ)) (HA.flagFace σ i)
              (((HA.flagFaceMap F σ i).f (0 + 1 + (1 : ℕ))).hom y') :=
        flagHStep_in F 1 (HA.flag_succ_eq 0 1) σ y
      rw [hstep, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, map_smul]
      by_cases hface : HA.flagFace σ i = τ
      · -- Only `i = 0` is possible!
        have hi0 : i = 0 := by
          fin_cases i
          · rfl
          · exfalso
            have h0 : σ 0 = τ 0 := congrArg (fun f : HA.BarFlag _ 1 => f 0) hface
            have h2 : σ 2 = top := (congrArg (fun f : HA.BarFlag _ 1 => f 1) hface).trans hτ
            have hlt1 : σ 0 < σ 1 := σ.strictMono (by decide : (0 : Fin 3) < 1)
            have hlt2 : σ 1 < σ 2 := σ.strictMono (by decide : (1 : Fin 3) < 2)
            have c1 := FModule.Strata.codim_strictAnti hlt1
            have c2 := FModule.Strata.codim_strictAnti hlt2
            rw [h0] at c1; rw [h2, c.codim_top t h] at c2; omega
          · exfalso
            have h1' : σ 1 = top := (congrArg (fun f : HA.BarFlag _ 1 => f 1) hface).trans hτ
            have hlt2 : σ 1 < σ 2 := σ.strictMono (by decide : (1 : Fin 3) < 2)
            have hle2 : σ 2 ≤ top := strata_le_top c t h (σ 2)
            rw [h1'] at hlt2
            exact not_lt_of_ge hle2 hlt2
        subst hi0
        have hσ1 : σ 1 = τ 0 := congrArg (fun f : HA.BarFlag _ 1 => f 0) hface
        have hσ2 : σ 2 = top := (congrArg (fun f : HA.BarFlag _ 1 => f 1) hface).trans hτ
        have hσ0_lt : σ 0 < τ 0 := by
          rw [← hσ1]; exact σ.strictMono (by decide : (0 : Fin 3) < 1)
        have hnot_le : ¬ (τ 0 ≤ σ 0) := fun hle => not_lt_of_ge hle hσ0_lt
        have hcomp : compFlag F 1 (0 + 1 + (1 : ℕ)) τ
            (HA.flagIn F 1 (0 + 1 + (1 : ℕ)) (HA.flagFace σ 0)
              (((HA.flagFaceMap F σ 0).f (0 + 1 + (1 : ℕ))).hom y')) =
            ((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (1 : ℕ))) hface)).hom)
              (((HA.flagFaceMap F σ 0).f (0 + 1 + (1 : ℕ))).hom y') := by
          subst hface
          rw [compFlag_flagIn_same]
          rfl
        rw [hcomp]
        have hrel_zero : (resX0.f 1).hom (toRel
            (((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (1 : ℕ))) hface)).hom)
              (((HA.flagFaceMap F σ 0).f (0 + 1 + (1 : ℕ))).hom y'))) = 0 := by
          have hσ0_top : σ 0 ≤ top := hσ0_lt.le.trans hfi.1
          have hnot_σ : ¬ IsTopPair (σ 0) (σ (Fin.last 2)) := fun H => by
            have := FModule.Strata.codim_strictAnti hσ0_lt
            have := H.1; omega
          have hbd_σ : bdTerm c.data t (σ.monotone (Fin.zero_le (Fin.last 2))) =
              relTerm c.data t hσ0_top := by
            refine (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last 2))) hnot_σ).trans ?_
            unfold relTerm
            have hrel_eq : ∀ (u : c.F.X.Strata t) (hu : σ (Fin.last 2) = u) (hle : σ 0 ≤ u),
                relV c.data t (σ.monotone (Fin.zero_le (Fin.last 2))) = relV c.data t hle := by
              rintro _ rfl _; rfl
            rw [hrel_eq top hσ2 hσ0_top]
          have hmap : toRel (((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (1 : ℕ)))
                hface)).hom) (((HA.flagFaceMap F σ 0).f (0 + 1 + (1 : ℕ))).hom y')) =
              relTot (c.subB.atlas t top) (c.data.valid t top) c.R
                (t := ⟨σ 0, hσ0_top⟩) (s := ⟨τ 0, hfi.1⟩) hσ0_lt
                (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                (((σ 0).codim : ℤ) - ((τ 0).codim : ℤ)) (codim_dim t hσ0_lt.le hfi.1)
                (c.data.units t top) (2 - ((σ 0).codim : ℤ)) 1 (by omega)
                (((relV c.data t hσ0_top).XIsoOfEq rfl).hom.hom
                  (((eqToHom hbd_σ).f (0 + 1 + (1 : ℕ))).hom y')) := by
            dsimp only [toRel]
            simp only [LinearMap.comp_apply]
            have hgen : ∀ (b : c.F.X.Strata t) (hb : b = top) (hσ0_b : σ 0 ≤ b) (hτ0_b : τ 0 ≤ b)
                (hnot_b : ¬ IsTopPair (τ 0) b)
                (hbd1 : bdTerm c.data t hτ0_b = relTerm c.data t hfi.1)
                (hbd2 : bdTerm c.data t hσ0_b = relTerm c.data t hσ0_top)
                (w : (bdTerm c.data t hσ0_b).X (0 + 1 + (1 : ℕ))),
                ((relV c.data t hfi.1).XIsoOfEq
                  (show (0 : ℤ) + 1 + (1 : ℕ) - ((τ 0).codim : ℤ) = 1 by omega)).hom.hom
                  (((eqToHom hbd1).f (0 + 1 + (1 : ℕ))).hom
                    (((bdMap c.data t hσ0_b hτ0_b hσ0_lt.le (le_refl b)).f (0 + 1 + (1 : ℕ))).hom w)) =
                relTot (c.subB.atlas t top) (c.data.valid t top) c.R
                  (t := ⟨σ 0, hσ0_top⟩) (s := ⟨τ 0, hfi.1⟩) hσ0_lt
                  (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                  (((σ 0).codim : ℤ) - ((τ 0).codim : ℤ)) (codim_dim t hσ0_lt.le hfi.1)
                  (c.data.units t top) (2 - ((σ 0).codim : ℤ)) 1 (by omega)
                  (((relV c.data t hσ0_top).XIsoOfEq rfl).hom.hom
                    (((eqToHom hbd2).f (0 + 1 + (1 : ℕ))).hom w)) := by
              rintro _ rfl hσ0_b hτ0_b hnot_b hbd1 hbd2 w
              rw [bdMap, dif_neg hnot_b]
              simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
              have hcancel : (((eqToHom hbd1).f (0 + 1 + (1 : ℕ))).hom
                  (((eqToHom (bdTerm_of_not c.data t hτ0_b hnot_b).symm).f (0 + 1 + (1 : ℕ))).hom
                    (((relMap c.data t hσ0_b hτ0_b hσ0_lt.le (le_refl top)).f (0 + 1 + (1 : ℕ))).hom
                      (((eqToHom (bdTerm_of_not c.data t hσ0_b (by
                        intro H; have := FModule.Strata.codim_strictAnti hσ0_lt
                        have := H.1; omega))).f (0 + 1 + (1 : ℕ))).hom w)))) =
                  ((relMap c.data t hσ0_b hτ0_b hσ0_lt.le (le_refl top)).f (0 + 1 + (1 : ℕ))).hom
                    (((eqToHom hbd2).f (0 + 1 + (1 : ℕ))).hom w) := by
                rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, eqToHom_trans, eqToHom_refl]
                rfl
              rw [hcancel]
              unfold relMap
              rw [(c.coh t).extend_self hσ0_b, shiftMap_id]
              simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
                ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
              rw [pushMap_of_ne c.data t hσ0_lt.le hτ0_b hσ0_lt.ne]
              have hpush : ∀ (q' : ℤ) (hq' : q' = 1)
                  (e1 : q' = (2 - ((σ 0).codim : ℤ)) + (((σ 0).codim : ℤ) - ((τ 0).codim : ℤ)))
                  (z : (relV c.data t hσ0_top).X (2 - ((σ 0).codim : ℤ))),
                  ((relV c.data t hfi.1).XIsoOfEq hq').hom.hom
                    (relTot (c.subB.atlas t top) (c.data.valid t top) c.R
                      (t := ⟨σ 0, hσ0_top⟩) (s := ⟨τ 0, hfi.1⟩) hσ0_lt
                      (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                      (((σ 0).codim : ℤ) - ((τ 0).codim : ℤ)) (codim_dim t hσ0_lt.le hfi.1)
                      (c.data.units t top) (2 - ((σ 0).codim : ℤ)) q' e1 z) =
                  relTot (c.subB.atlas t top) (c.data.valid t top) c.R
                    (t := ⟨σ 0, hσ0_top⟩) (s := ⟨τ 0, hfi.1⟩) hσ0_lt
                    (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                    (((σ 0).codim : ℤ) - ((τ 0).codim : ℤ)) (codim_dim t hσ0_lt.le hfi.1)
                    (c.data.units t top) (2 - ((σ 0).codim : ℤ)) 1 (by omega) z := by
                rintro _ rfl _ _; rfl
              exact hpush _ _ (by push_cast; ring) (((eqToHom hbd2).f (0 + 1 + (1 : ℕ))).hom w)
            subst hface
            exact hgen (σ (Fin.last 2)) hσ2 (σ.monotone (Fin.zero_le (Fin.last 2)))
              ((HA.flagFace σ 0).monotone (Fin.zero_le (Fin.last 1))) hnot_τ hbd_eq hbd_σ y'
          rw [hmap]
          have hL_empty : ∀ z ∈ (pointK x0).1,
              ∀ hz : (c.subB.atlas t top).baseStrata.level z.val ≤ ⟨σ 0, hσ0_top⟩,
                (⟨z.val, hz⟩ : ↥(closedStratum (c.subB.atlas t top).baseStrata ⟨σ 0, hσ0_top⟩)) ∈
                  (⟨∅, isCompact_empty⟩ : KSet _).1 := fun z hz hlev => by
            rw [Set.mem_singleton_iff.1 hz, hx0_lev] at hlev
            exact (hnot_le hlev).elim
          have hres := relTot_res (c.subB.atlas t top) (c.data.valid t top) c.R
            (t := ⟨σ 0, hσ0_top⟩) (s := ⟨τ 0, hfi.1⟩) hσ0_lt
            (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
            (((σ 0).codim : ℤ) - ((τ 0).codim : ℤ)) (codim_dim t hσ0_lt.le hfi.1)
            (c.data.units t top) ⟨∅, isCompact_empty⟩ (pointK x0) hL_empty
            (Set.empty_subset _) (Set.subset_univ _) (2 - ((σ 0).codim : ℤ)) 1 (by omega)
            (((relV c.data t hσ0_top).XIsoOfEq
              (show (0 : ℤ) + 1 + (1 : ℕ) - ((σ 0).codim : ℤ) = 2 - ((σ 0).codim : ℤ) by omega)).hom.hom
              (((eqToHom hbd_σ).f (0 + 1 + (1 : ℕ))).hom y'))
          refine hres.trans ?_
          have hs := rel_empty_subsingleton (closedA c.data t hσ0_top) c.R
            (c.data.units t top) (2 - ((σ 0).codim : ℤ))
          have h0 : (HA.flagSumMap
              (relDiagramRes (closedAtlas (c.subB.atlas t top) (c.data.valid t top) ⟨σ 0, hσ0_top⟩)
                c.R (c.data.units t top) (fullSupport _) ⟨∅, isCompact_empty⟩ (Set.empty_subset _))
              (2 - ((σ 0).codim : ℤ)))
              (((relV c.data t hσ0_top).XIsoOfEq
                (show (0 : ℤ) + 1 + (1 : ℕ) - ((σ 0).codim : ℤ) = 2 - ((σ 0).codim : ℤ) by omega)).hom.hom
                (((eqToHom hbd_σ).f (0 + 1 + (1 : ℕ))).hom y')) = 0 := hs.elim _ 0
          rw [h0, LinearMap.map_zero]
        rw [hrel_zero, smul_zero]
      · rw [compFlag_flagIn_ne F 1 _ hface, LinearMap.map_zero, LinearMap.map_zero, smul_zero]
    exact LinearMap.congr_fun hL (compCol F 0 2 β)
  -- Combine `h1`, `hVer`, `hHor`
  have hd0 : (((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).obj (pointK x0)).d 0 1).hom
      ((resX0.f 0).hom (cornerComponentTop c t h τ hτ hc hfi.1 β)) = 0 := by
    have h2 := congrArg (fun z => (resX0.f 1).hom (toRel z)) h1
    dsimp only at h2
    rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.map_neg, LinearMap.map_neg,
      LinearMap.map_add, LinearMap.map_add, hHor, hVer, zero_add, neg_neg] at h2
    exact h2.symm
  exact LongExact.exists_cycle
    (C := (virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).obj (pointK x0))
    0 1 rfl ((resX0.f 0).hom (cornerComponentTop c t h τ hτ hc hfi.1 β)) hd0

/-- Helper for `beta_eq_top`: for `σ ≠ τ`, the `σ`-summand of the horizontal boundary vanishes
after restricting to `pointK x1`. -/
private theorem beta_eq_top_hHor_ne
    (τ : HA.BarFlag (c.F.X.Strata t) 1) (hτ : τ (Fin.last 1) = c.top t h)
    (hc : (τ 0).codim = 1)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t (τ 0) (c.top t h))
    (x1 : ↥(closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨c.top t h, le_refl _⟩))
    (hx1_lev : (c.subB.atlas t (c.top t h)).baseStrata.level x1.val = ⟨τ 0, hfi.1⟩)
    (σ : HA.BarFlag (c.F.X.Strata t) 1) (hσ_eq : σ ≠ τ)
    (y' : (HA.flagValue (bdDiag (c.coh t)) σ).X (0 + 1 + (0 : ℕ))) :
    ((((virtualBd (closedA c.data t (le_refl (c.top t h))) c.R (c.data.units t (c.top t h))).res
        (fullSupport _) (pointK x1) (Set.subset_univ _)).f 1).hom
      (((eqToHom (bdTerm_top c.data t (le_refl (c.top t h))
          ⟨c.codim_top t h, c.codim_top t h⟩)).f 1).hom
        (compFlag (bdDiag (c.coh t)) 0 (0 + 1 + (0 : ℕ)) (HA.vertexFlag (c.top t h))
          (HA.flagIn (bdDiag (c.coh t)) 0 (0 + 1 + (0 : ℕ)) (HA.flagFace σ 0)
            (((HA.flagFaceMap (bdDiag (c.coh t)) σ 0).f (0 + 1 + (0 : ℕ))).hom y'))))) = 0 := by
  let top := c.top t h
  let F := bdDiag (c.coh t)
  have htop_pair : IsTopPair top top := ⟨c.codim_top t h, c.codim_top t h⟩
  let toBd : (HA.flagValue F (HA.vertexFlag top)).X (0 + 1 + (0 : ℕ)) →ₗ[c.R]
      (bdV c.data t (le_refl top)).X 1 :=
    ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
  let resX1Bd := ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).res
    (fullSupport _) (pointK x1) (Set.subset_univ _))
  change (resX1Bd.f 1).hom (toBd (compFlag F 0 (0 + 1 + (0 : ℕ)) (HA.vertexFlag top)
    (HA.flagIn F 0 (0 + 1 + (0 : ℕ)) (HA.flagFace σ 0)
      (((HA.flagFaceMap F σ 0).f (0 + 1 + (0 : ℕ))).hom y')))) = 0
  by_cases hσ1 : σ (Fin.last 1) = top
  · have hσ0_ne : σ 0 ≠ τ 0 := fun h0 => hσ_eq (DFunLike.ext _ _ fun i => by
      fin_cases i
      · exact h0
      · exact hσ1.trans hτ.symm)
    have hσ0_lt : σ 0 < top := by
      rw [← hσ1]; exact σ.strictMono (by decide : (0 : Fin 2) < Fin.last 1)
    have hnot_le : ¬ (τ 0 ≤ σ 0) := fun hle => by
      have c1 := FModule.Strata.codim_strictAnti hσ0_lt
      have c2 := FModule.Strata.codim_strictAnti (lt_of_le_of_ne hle hσ0_ne.symm)
      rw [c.codim_top t h] at c1
      omega
    have hface : HA.flagFace σ 0 = HA.vertexFlag top :=
      DFunLike.ext _ _ fun i => by fin_cases i; exact hσ1
    have hcomp : compFlag F 0 (0 + 1 + (0 : ℕ)) (HA.vertexFlag top)
        (HA.flagIn F 0 (0 + 1 + (0 : ℕ)) (HA.flagFace σ 0)
          (((HA.flagFaceMap F σ 0).f (0 + 1 + (0 : ℕ))).hom y')) =
        ((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (0 : ℕ))) hface)).hom)
          (((HA.flagFaceMap F σ 0).f (0 + 1 + (0 : ℕ))).hom y') :=
      compFlag_flagIn_eq F 0 (0 + 1 + (0 : ℕ)) hface _
    rw [hcomp]
    have hnot_σ : ¬ IsTopPair (σ 0) (σ (Fin.last 1)) := fun H => by
      have := FModule.Strata.codim_strictAnti hσ0_lt
      rw [c.codim_top t h] at this; have := H.1; omega
    have hbd_σ : ∃ z : (relV c.data t hσ0_lt.le).X (1 - ((σ 0).codim : ℤ)),
        toBd (((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (0 : ℕ)))
          hface)).hom) (((HA.flagFaceMap F σ 0).f (0 + 1 + (0 : ℕ))).hom y')) =
        pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
          (t := ⟨σ 0, hσ0_lt.le⟩) (s := ⟨top, le_refl _⟩) hσ0_lt
          (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
          ((σ 0).codim : ℤ) (by
            rw [cornerAtlas_dim c t top top (le_refl _),
              cornerAtlas_dim c t top (σ 0) hσ0_lt.le]
            unfold cornerDim; rw [c.codim_top t h]; push_cast; ring)
          (c.data.units t top) (1 - ((σ 0).codim : ℤ)) 1 (by omega) z := by
      have h1' : (HA.flagFace σ 0) 0 = σ (Fin.last 1) := rfl
      have h2' : (HA.flagFace σ 0) (Fin.last 0) = σ (Fin.last 1) := rfl
      have htp' : IsTopPair ((HA.flagFace σ 0) 0) ((HA.flagFace σ 0) (Fin.last 0)) := by
        rw [h1', h2', hσ1]; exact htop_pair
      have hrel_σ : relTerm c.data t (σ.monotone (Fin.zero_le (Fin.last 1))) =
          relTerm c.data t hσ0_lt.le := by
        unfold relTerm
        have hrel_eq : ∀ (u : c.F.X.Strata t) (hu : σ (Fin.last 1) = u) (hle : σ 0 ≤ u),
            relV c.data t (σ.monotone (Fin.zero_le (Fin.last 1))) = relV c.data t hle := by
          rintro _ rfl _; rfl
        rw [hrel_eq top hσ1 hσ0_lt.le]
      refine ⟨((eqToHom hrel_σ).f 1).hom
        (((eqToHom (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last 1)))
          hnot_σ)).f (0 + 1 + (0 : ℕ))).hom y'), ?_⟩
      change ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
        ((eqToHom (congrArg (fun η => (HA.flagValue (bdDiag (c.coh t)) η).X (0 + 1 + (0 : ℕ)))
          hface)).hom
          (((bdMap c.data t (σ.monotone (Fin.zero_le (Fin.last 1)))
            ((HA.flagFace σ 0).monotone (Fin.zero_le (Fin.last 0)))
            (σ.monotone (Fin.zero_le _))
            (σ.monotone (Fin.le_last _))).f (0 + 1 + (0 : ℕ))).hom y')) = _
      rw [bdMap, dif_pos htp', dif_neg hnot_σ]
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      have h_end : ∀ (b : c.F.X.Strata t) (hb' : b = top) (hb_tp : IsTopPair b b)
          (h_le : σ 0 ≤ b) (h_lt : σ 0 < b)
          (h_eq : relTerm c.data t h_le = relTerm c.data t hσ0_lt.le)
          (z : (relTerm c.data t h_le).X (0 + 1 + (0 : ℕ))),
          ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
            ((eqToHom (show (bdTerm c.data t (le_refl b)).X (0 + 1 + (0 : ℕ)) =
              (bdTerm c.data t (le_refl top)).X (0 + 1 + (0 : ℕ)) by subst hb'; rfl)).hom
              (((eqToHom (bdTerm_top c.data t (le_refl b) hb_tp).symm).f (0 + 1 + (0 : ℕ))).hom
                (((bdPush c.data t h_lt (le_refl b) hb_tp.1).f (0 + 1 + (0 : ℕ))).hom
                  (((shiftMap (extendMap c.data t h_le (le_refl b)) ((σ 0).codim : ℤ)).f (0 + 1 + (0 : ℕ))).hom z)))) =
          bdFlag c.data t hσ0_lt (le_refl top) (c.codim_top t h) (1 - ((σ 0).codim : ℤ)) 1 (by omega)
            (((eqToHom h_eq).f 1).hom z) := by
        rintro b rfl _ _ _ _ z
        rw [(c.coh t).extend_self hσ0_lt.le, shiftMap_id]
        simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
          eqToHom_refl, CategoryTheory.eqToHom_refl]
        have hcancel_eq : ∀ {C₁ C₂ : CochainComplex (ModuleCat c.R) ℤ} (h : C₁ = C₂)
            (x : C₂.X (0 + 1 + (0 : ℕ))),
            ((eqToHom h).f 1).hom (((eqToHom h.symm).f (0 + 1 + (0 : ℕ))).hom x) = x := by
          rintro C _ rfl x; rfl
        rw [hcancel_eq]
        rfl
      have hbd_push : bdFlag c.data t hσ0_lt (le_refl top) (c.codim_top t h) (1 - ((σ 0).codim : ℤ)) 1 (by omega) =
          pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
            (t := ⟨σ 0, hσ0_lt.le⟩) (s := ⟨top, le_refl _⟩) hσ0_lt
            (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
            ((σ 0).codim : ℤ) (by
              rw [cornerAtlas_dim c t top top (le_refl _),
                cornerAtlas_dim c t top (σ 0) hσ0_lt.le]
              unfold cornerDim; rw [c.codim_top t h]; push_cast; ring)
            (c.data.units t top) (1 - ((σ 0).codim : ℤ)) 1 (by omega) := rfl
      rw [← hbd_push]
      exact h_end (σ (Fin.last 1)) hσ1 htp'
        (σ.monotone (Fin.zero_le (Fin.last 1)))
        (lt_of_le_of_ne (σ.monotone (Fin.zero_le (Fin.last 1)))
          (by rw [hσ1]; exact hσ0_lt.ne))
        hrel_σ
        (((eqToHom (bdTerm_of_not c.data t (σ.monotone (Fin.zero_le (Fin.last 1)))
          hnot_σ)).f (0 + 1 + (0 : ℕ))).hom y')
    obtain ⟨z, hz⟩ := hbd_σ
    rw [hz]
    have hL_empty : ∀ p ∈ (pointK x1).1,
        ∀ hp : (c.subB.atlas t top).baseStrata.level p.val ≤ ⟨σ 0, hσ0_lt.le⟩,
          (⟨p.val, hp⟩ : ↥(closedStratum (c.subB.atlas t top).baseStrata ⟨σ 0, hσ0_lt.le⟩)) ∈
            (⟨∅, isCompact_empty⟩ : KSet _).1 := fun p hp hlev => by
      rw [Set.mem_singleton_iff.1 hp, hx1_lev] at hlev
      exact (hnot_le hlev).elim
    refine (pushTot_res (c.subB.atlas t top) (c.data.valid t top) c.R
      (t := ⟨σ 0, hσ0_lt.le⟩) (s := ⟨top, le_refl _⟩) hσ0_lt
      (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
      ((σ 0).codim : ℤ) _ (c.data.units t top)
      ⟨∅, isCompact_empty⟩ (pointK x1) hL_empty
      (Set.empty_subset _) (Set.subset_univ _) (1 - ((σ 0).codim : ℤ)) 1 (by omega) z).trans ?_
    have hs := rel_empty_subsingleton (closedA c.data t hσ0_lt.le) c.R
      (c.data.units t top) (1 - ((σ 0).codim : ℤ))
    have h0 : (HA.flagSumMap
        (relDiagramRes (closedAtlas (c.subB.atlas t top) (c.data.valid t top) ⟨σ 0, hσ0_lt.le⟩)
          c.R (c.data.units t top) (fullSupport _) ⟨∅, isCompact_empty⟩ (Set.empty_subset _))
        (1 - ((σ 0).codim : ℤ))) z = 0 := hs.elim _ 0
    rw [h0, LinearMap.map_zero]
  · have hne : HA.flagFace σ 0 ≠ HA.vertexFlag top := fun h =>
      hσ1 (congrArg (fun f : HA.BarFlag _ 0 => f 0) h)
    rw [compFlag_flagIn_ne F 0 _ hne, LinearMap.map_zero, LinearMap.map_zero]

/-- Projecting `BetaEq` onto `(p = 0, vertexFlag top)` and restricting to `pointK x1` produces a
cone cycle `Wx0` cohomologous to `res_{pointK x1} W` whose boundary component is
`(-1) • pushTot (res_{pointK x0} (cornerComponentTop ...))`. -/
theorem beta_eq_top (hβ : BetaEq c t h W β κ)
    (τ : HA.BarFlag (c.F.X.Strata t) 1) (hτ : τ (Fin.last 1) = c.top t h)
    (hc : (τ 0).codim = 1)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t (τ 0) (c.top t h))
    (hlt : τ 0 < c.top t h)
    (x0 : ↥(closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨τ 0, hfi.1⟩))
    (x1 : ↥(closedStratum (c.subB.atlas t (c.top t h)).baseStrata ⟨c.top t h, le_refl _⟩))
    (h01 : x0.val = x1.val)
    (hx1_lev : (c.subB.atlas t (c.top t h)).baseStrata.level x1.val = ⟨τ 0, hfi.1⟩) :
    ∃ Wx0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
        (c.data.units t (c.top t h))).app (pointK x1))).cycles 0,
      (((HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
          (c.data.units t (c.top t h))).app (pointK x1))).iCycles 0).hom Wx0).1 =
        (-1 : c.R) • pushTot (c.subB.atlas t (c.top t h)) (c.data.valid t (c.top t h)) c.R
          (t := ⟨τ 0, hfi.1⟩) (s := ⟨c.top t h, le_refl _⟩) hlt (pointK x0) (pointK x1)
          (face_gen_hK (c.subB.atlas t (c.top t h)) x0 x1 h01) 1
          (face_dim c t (τ 0) (c.top t h) hfi) (c.data.units t (c.top t h)) 0 1 (by norm_num)
          ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t (c.top t h))).res
            (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
            (cornerComponentTop c t h τ hτ hc hfi.1 β)) ∧
      HomologicalComplex.homologyMap
        ((HA.kCone (virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
          (c.data.units t (c.top t h)))).res (fullSupport _) (pointK x1) (Set.subset_univ _)) 0
        (((HA.cone (c.vArrow t h)).homologyπ 0).hom W) =
      ((HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl (c.top t h))) c.R
        (c.data.units t (c.top t h))).app (pointK x1))).homologyπ 0).hom Wx0 := by
  let top := c.top t h
  let F := bdDiag (c.coh t)
  have htop_pair : IsTopPair top top := ⟨c.codim_top t h, c.codim_top t h⟩
  let toBd : (HA.flagValue F (HA.vertexFlag top)).X (0 + 1 + (0 : ℕ)) →ₗ[c.R]
      (bdV c.data t (le_refl top)).X 1 :=
    ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
  let resX1Bd := ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).res
    (fullSupport _) (pointK x1) (Set.subset_univ _))
  -- Apply `compAt F (0 + 1) 0 (HA.vertexFlag top)` to `hβ`
  have h1 := congrArg (compAt F (0 + 1) 0 (HA.vertexFlag top)) hβ
  have h_incl : compAt F (0 + 1) 0 (HA.vertexFlag top) (c.incl t h (0 + 1) κ) = 0 := by
    refine compAt_inclSum_zero F (belowTop top) (0 + 1) 0 (HA.vertexFlag top) (fun σ hσ => ?_) κ
    have h0 : (σ 0).1 = top := congrArg (fun f : HA.BarFlag _ 0 => f 0) hσ
    exact (σ 0).2 h0
  have h_top : toBd (compAt F (0 + 1) 0 (HA.vertexFlag top)
      (((bdTop (c.coh t) top (c.codim_top t h)).f 1).hom
        (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)) =
      (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1 := by
    unfold toBd bdTop HA.vertexIncl
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    change ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
      (compAt F 1 0 (HA.vertexFlag top)
        (HA.flagSumIn F 0 1 (HA.flagIn F 0 (1 + ((0 : ℕ) : ℤ)) (HA.vertexFlag top)
          (((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair).symm).f 1).hom
            (((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)))) = _
    simp only [compAt, LinearMap.comp_apply, compCol_flagSumIn_same, compFlag_flagIn_same]
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, eqToHom_trans, eqToHom_refl]
    rfl
  -- Define `β0` in `(bdV ...).X 0`
  let β0 : (bdV c.data t (le_refl top)).X 0 :=
    ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 0).hom
      (compAt F 0 0 (HA.vertexFlag top) β)
  have hVer : toBd (compAt F (0 + 1) 0 (HA.vertexFlag top) (HA.flagVer F 0 β)) =
      ((bdV c.data t (le_refl top)).d 0 1).hom β0 := by
    rw [compAt_flagVer F 0 0 (HA.vertexFlag top) β, pow_zero, one_smul]
    unfold toBd β0
    exact (ConcreteCategory.congr_hom
      ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).comm 0 1)
      (compAt F 0 0 (HA.vertexFlag top) β)).symm
  have hnot_τ : ¬ IsTopPair (τ 0) (τ (Fin.last 1)) := fun H => by have := H.1; omega
  have hbd_eq : bdTerm c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) =
      relTerm c.data t hfi.1 := by
    rw [bdTerm_of_not c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) hnot_τ]
    unfold relTerm
    rw [relVEqTop c t hτ (τ.monotone (Fin.zero_le (Fin.last 1))) hfi.1]
  -- Compute `resX1Bd.f 1 (toBd (compAt F (0 + 1) 0 (HA.vertexFlag top) (HA.flagHor F 0 β)))`
  have hHor : (resX1Bd.f 1).hom (toBd (compAt F (0 + 1) 0 (HA.vertexFlag top) (HA.flagHor F 0 β))) =
      pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
        (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
        (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
        (c.data.units t top) 0 1 (by norm_num)
        ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
          (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
          (cornerComponentTop c t h τ hτ hc hfi.1 β)) := by
    rw [compAt_flagHor F 0 0 (HA.vertexFlag top) β,
      cornerComponentTop_eq c t h τ hτ hc hfi.1 β hbd_eq]
    let L : HA.flagColumn F 1 (0 + (1 : ℕ)) →ₗ[c.R]
        ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X 1 :=
      (resX1Bd.f 1).hom.comp (toBd.comp ((compFlag F 0 (0 + 1 + (0 : ℕ)) (HA.vertexFlag top)).comp
        (HA.flagHStep F 0 (HA.flag_succ_eq 0 0))))
    let R_map : HA.flagColumn F 1 (0 + (1 : ℕ)) →ₗ[c.R]
        ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X 1 :=
      (pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
        (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
        (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
        (c.data.units t top) 0 1 (by norm_num)).comp
        ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
          (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom.comp
          ((((relV c.data t hfi.1).XIsoOfEq
              (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom).comp
            ((((eqToHom hbd_eq).f (0 + (1 : ℕ))).hom).comp
              (compFlag F 1 (0 + (1 : ℕ)) τ))))
    change L (compCol F 0 1 β) = R_map (compCol F 0 1 β)
    have hLR : L = R_map := by
      refine DirectSum.linearMap_ext c.R fun σ => LinearMap.ext fun y => ?_
      change (resX1Bd.f 1).hom (toBd (compFlag F 0 _ (HA.vertexFlag top)
        (HA.flagHStep F 0 (HA.flag_succ_eq 0 0) (HA.flagIn F 1 _ σ y)))) = R_map (HA.flagIn F 1 _ σ y)
      let y' : (HA.flagValue F σ).X (0 + 1 + (0 : ℕ)) :=
        ((HA.flagValue F σ).XIsoOfEq (HA.flag_succ_eq 0 0)).hom.hom y
      have hstep : HA.flagHStep F 0 (HA.flag_succ_eq 0 0) (HA.flagIn F 1 (0 + (1 : ℕ)) σ y) =
          ∑ i : Fin 2, ((-1 : c.R) ^ i.val) •
            HA.flagIn F 0 (0 + 1 + (0 : ℕ)) (HA.flagFace σ i)
              (((HA.flagFaceMap F σ i).f (0 + 1 + (0 : ℕ))).hom y') :=
        flagHStep_in F 0 (HA.flag_succ_eq 0 0) σ y
      rw [hstep, map_sum, map_sum, map_sum, Fin.sum_univ_two]
      have h1_zero : compFlag F 0 (0 + 1 + (0 : ℕ)) (HA.vertexFlag top)
          (((-1 : c.R) ^ (1 : Fin 2).val) • HA.flagIn F 0 (0 + 1 + (0 : ℕ)) (HA.flagFace σ 1)
            (((HA.flagFaceMap F σ 1).f (0 + 1 + (0 : ℕ))).hom y')) = 0 := by
        rw [map_smul, compFlag_flagIn_ne F 0 _ (flagFace_ne_top_of_one c t h σ), smul_zero]
      rw [h1_zero, map_zero, map_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
      by_cases hσ_eq : σ = τ
      · subst σ
        have hface : HA.flagFace τ 0 = HA.vertexFlag top :=
          DFunLike.ext _ _ fun i => by fin_cases i; exact hτ
        have hcomp : compFlag F 0 (0 + 1 + (0 : ℕ)) (HA.vertexFlag top)
            (HA.flagIn F 0 (0 + 1 + (0 : ℕ)) (HA.flagFace τ 0)
              (((HA.flagFaceMap F τ 0).f (0 + 1 + (0 : ℕ))).hom y')) =
            ((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (0 : ℕ))) hface)).hom)
              (((HA.flagFaceMap F τ 0).f (0 + 1 + (0 : ℕ))).hom y') :=
          compFlag_flagIn_eq F 0 (0 + 1 + (0 : ℕ)) hface _
        rw [hcomp]
        have hR : R_map (HA.flagIn F 1 (0 + (1 : ℕ)) τ y) =
            pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
              (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
              (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
              (c.data.units t top) 0 1 (by norm_num)
              ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
                (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
                (((relV c.data t hfi.1).XIsoOfEq
                    (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
                  (((eqToHom hbd_eq).f (0 + (1 : ℕ))).hom y))) := by
          change pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
              (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
              (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
              (c.data.units t top) 0 1 (by norm_num)
              ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
                (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
                (((relV c.data t hfi.1).XIsoOfEq
                    (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
                  (((eqToHom hbd_eq).f (0 + (1 : ℕ))).hom
                    (compFlag F 1 (0 + (1 : ℕ)) τ (HA.flagIn F 1 (0 + (1 : ℕ)) τ y))))) = _
          rw [compFlag_flagIn_same]
        rw [hR]
        have hy_eq : ((relV c.data t hfi.1).XIsoOfEq
              (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
              (((eqToHom hbd_eq).f (0 + (1 : ℕ))).hom y) =
            ((relV c.data t hfi.1).XIsoOfEq
              (show (0 : ℤ) + 1 + (0 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
              (((eqToHom hbd_eq).f (0 + 1 + (0 : ℕ))).hom y') := by
          have hgen : ∀ (a b : ℤ) (eab : a = b)
              (ha : a - ((τ 0).codim : ℤ) = 0) (hb : b - ((τ 0).codim : ℤ) = 0)
              (w : (HA.flagValue F τ).X a),
              ((relV c.data t hfi.1).XIsoOfEq ha).hom.hom (((eqToHom hbd_eq).f a).hom w) =
                ((relV c.data t hfi.1).XIsoOfEq hb).hom.hom
                  (((eqToHom hbd_eq).f b).hom (((HA.flagValue F τ).XIsoOfEq eab).hom.hom w)) := by
            rintro a _ rfl _ _ w; rfl
          exact hgen _ _ (HA.flag_succ_eq 0 0) _ _ y
        have hbd : toBd (((eqToHom (congrArg (fun η => (HA.flagValue F η).X (0 + 1 + (0 : ℕ)))
              hface)).hom) (((HA.flagFaceMap F τ 0).f (0 + 1 + (0 : ℕ))).hom y')) =
            pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
              (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt
              (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
              1 (face_dim c t (τ 0) top hfi) (c.data.units t top) 0 1 (by norm_num)
              (((relV c.data t hfi.1).XIsoOfEq
                  (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
                (((eqToHom hbd_eq).f (0 + (1 : ℕ))).hom y)) := by
          rw [hy_eq]
          unfold toBd HA.flagFaceMap F
          have hmap_eq : ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
              (((eqToHom (congrArg (fun η => (HA.flagValue (bdDiag (c.coh t)) η).X (0 + 1 + (0 : ℕ)))
                hface)).hom)
                (((bdMap c.data t (τ.monotone (Fin.zero_le (Fin.last 1)))
                  ((HA.flagFace τ 0).monotone (Fin.zero_le (Fin.last 0)))
                  (τ.monotone (Fin.zero_le _))
                  (τ.monotone (Fin.le_last _))).f (0 + 1 + (0 : ℕ))).hom y')) =
              bdFlag c.data t hlt (le_refl top) (c.codim_top t h) 0 1 (by omega)
                (((relV c.data t hfi.1).XIsoOfEq
                    (show (0 : ℤ) + 1 + (0 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
                  (((eqToHom hbd_eq).f (0 + 1 + (0 : ℕ))).hom y')) := by
            have hb : τ (Fin.last 1) = top := hτ
            have h1' : (HA.flagFace τ 0) 0 = τ (Fin.last 1) := rfl
            have h2' : (HA.flagFace τ 0) (Fin.last 0) = τ (Fin.last 1) := rfl
            have htp' : IsTopPair ((HA.flagFace τ 0) 0) ((HA.flagFace τ 0) (Fin.last 0)) := by
              rw [h1', h2', hb]; exact htop_pair
            rw [bdMap, dif_pos htp', dif_neg hnot_τ]
            simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
            have h_end : ∀ (b : c.F.X.Strata t) (hb' : b = top) (hb_tp : IsTopPair b b)
                (h_le : τ 0 ≤ b) (h_lt : τ 0 < b)
                (h_eq : relTerm c.data t h_le = relTerm c.data t hfi.1)
                (z : (relTerm c.data t h_le).X (0 + 1 + (0 : ℕ))),
                ((eqToHom (bdTerm_top c.data t (le_refl top) htop_pair)).f 1).hom
                  ((eqToHom (show (bdTerm c.data t (le_refl b)).X (0 + 1 + (0 : ℕ)) =
                    (bdTerm c.data t (le_refl top)).X (0 + 1 + (0 : ℕ)) by subst hb'; rfl)).hom
                    (((eqToHom (bdTerm_top c.data t (le_refl b) hb_tp).symm).f (0 + 1 + (0 : ℕ))).hom
                      (((bdPush c.data t h_lt (le_refl b) hb_tp.1).f (0 + 1 + (0 : ℕ))).hom
                        (((shiftMap (extendMap c.data t h_le (le_refl b)) ((τ 0).codim : ℤ)).f (0 + 1 + (0 : ℕ))).hom z)))) =
                bdFlag c.data t hlt (le_refl top) (c.codim_top t h) 0 1 (by omega)
                  (((relV c.data t hfi.1).XIsoOfEq
                    (show (0 : ℤ) + 1 + (0 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
                    (((eqToHom h_eq).f 1).hom z)) := by
              rintro b rfl _ _ _ _ z
              rw [(c.coh t).extend_self hfi.1, shiftMap_id]
              simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
                eqToHom_refl, CategoryTheory.eqToHom_refl]
              have hcancel_eq : ∀ {C₁ C₂ : CochainComplex (ModuleCat c.R) ℤ} (h : C₁ = C₂)
                  (x : C₂.X (0 + 1 + (0 : ℕ))),
                  ((eqToHom h).f 1).hom (((eqToHom h.symm).f (0 + 1 + (0 : ℕ))).hom x) = x := by
                rintro C _ rfl x; rfl
              rw [hcancel_eq]
              change bdFlag c.data t hlt (le_refl top) (c.codim_top t h)
                (1 - ((τ 0).codim : ℤ)) 1 (by omega) z = _
              have he0 : (1 : ℤ) - ((τ 0).codim : ℤ) = 0 := by omega
              have : ∀ (q1 q2 : ℤ) (hq : q1 = q2) (h1 : (1 : ℤ) = q1 + ((τ 0).codim : ℤ))
                  (h2 : (1 : ℤ) = q2 + ((τ 0).codim : ℤ)) (w : (relV c.data t hfi.1).X q1),
                  bdFlag c.data t hlt (le_refl top) (c.codim_top t h) q1 1 h1 w =
                    bdFlag c.data t hlt (le_refl top) (c.codim_top t h) q2 1 h2
                      (((relV c.data t hfi.1).XIsoOfEq hq).hom.hom w) := by
                rintro q1 q2 rfl _ _ w; rfl
              exact this _ 0 he0 _ _ z
            have h_rel_eq : relTerm c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) =
                relTerm c.data t hfi.1 := by
              unfold relTerm
              rw [relVEqTop c t hb (τ.monotone (Fin.zero_le (Fin.last 1))) hfi.1]
            have hcomp_eq : ((eqToHom h_rel_eq).f 1).hom
                (((eqToHom (bdTerm_of_not c.data t (τ.monotone (Fin.zero_le (Fin.last 1))) hnot_τ)).f 1).hom y') =
                ((eqToHom hbd_eq).f (0 + 1 + (0 : ℕ))).hom y' := by
              rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, eqToHom_trans]
              rfl
            rw [← hcomp_eq]
            exact h_end (τ (Fin.last 1)) hb htp' _ _ h_rel_eq _
          exact hmap_eq.trans (by
            have hc1 : ((τ 0).codim : ℤ) = 1 := by exact_mod_cast hc
            have hbd_push : bdFlag c.data t hlt (le_refl top) (c.codim_top t h) 0 1 (by omega) =
                pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
                  (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt
                  (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                  ((τ 0).codim : ℤ) (by
                    rw [cornerAtlas_dim c t top top (le_refl _),
                      cornerAtlas_dim c t top (τ 0) hfi.1]
                    unfold cornerDim; rw [c.codim_top t h]; push_cast; ring)
                  (c.data.units t top) 0 1 (by omega) := rfl
            rw [hbd_push]
            have : ∀ (k1 k2 : ℤ) (hk : k1 = k2) (h1 : _) (h2 : _) (e1 : _) (e2 : _) (w : _),
                pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
                  (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt
                  (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                  k1 h1 (c.data.units t top) 0 1 e1 w =
                pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
                  (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt
                  (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
                  k2 h2 (c.data.units t top) 0 1 e2 w := by
              rintro k1 k2 rfl _ _ _ _ w; rfl
            exact this _ 1 hc1 _ _ _ _ _)
        rw [hbd]
        exact pushTot_res (c.subB.atlas t top) (c.data.valid t top) c.R
          (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt
          (fullSupport _) (fullSupport _) (fun _ _ _ => Set.mem_univ _)
          1 (face_dim c t (τ 0) top hfi) (c.data.units t top)
          (pointK x0) (pointK x1) (face_gen_hK (c.subB.atlas t top) x0 x1 h01)
          (Set.subset_univ _) (Set.subset_univ _) 0 1 (by norm_num) _
      · -- `σ ≠ τ`: RHS is 0!
        have hR : R_map (HA.flagIn F 1 (0 + (1 : ℕ)) σ y) = 0 := by
          change pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
              (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
              (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
              (c.data.units t top) 0 1 (by norm_num)
              ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
                (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
                (((relV c.data t hfi.1).XIsoOfEq
                    (show (0 : ℤ) + (1 : ℕ) - ((τ 0).codim : ℤ) = 0 by omega)).hom.hom
                  (((eqToHom hbd_eq).f (0 + (1 : ℕ))).hom
                    (compFlag F 1 (0 + (1 : ℕ)) τ (HA.flagIn F 1 (0 + (1 : ℕ)) σ y))))) = 0
          rw [compFlag_flagIn_ne F 1 _ hσ_eq]
          simp only [LinearMap.map_zero]
        rw [hR]
        exact beta_eq_top_hHor_ne (c := c) (t := t) (h := h) τ hτ hc hfi x1 hx1_lev σ hσ_eq y'
    exact LinearMap.congr_fun hLR (compCol F 0 1 β)
  -- Combine `h1`, `h_incl`, `h_top`, `hVer`, `hHor` at `pointK x1`:
  have hEq : (resX1Bd.f 1).hom ((((HA.cone (c.vArrow t h)).iCycles 0).hom W).1) +
      (((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).d 0 1).hom
        ((resX1Bd.f 0).hom β0) =
      (-1 : c.R) • pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
        (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
        (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
        (c.data.units t top) 0 1 (by norm_num)
        ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
          (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
          (cornerComponentTop c t h τ hτ hc hfi.1 β)) := by
    have h2 := congrArg (fun z => (resX1Bd.f 1).hom (toBd z)) h1
    dsimp only [id_eq] at h2
    rw [h_incl, show HA.flagD F 0 β = HA.flagHor F 0 β + HA.flagVer F 0 β from rfl] at h2
    simp only [map_zero, map_sub, map_neg, map_add] at h2
    rw [h_top, hVer, hHor] at h2
    have hcomm : (((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj
          (pointK x1)).d 0 1).hom ((resX1Bd.f 0).hom β0) =
        (resX1Bd.f 1).hom (((bdV c.data t (le_refl top)).d 0 1).hom β0) := by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (resX1Bd.comm 0 1)) β0
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h
    rw [← hcomm] at h2
    rw [neg_one_smul]
    -- `h2 : 0 = - W1 - (P + d β0)` → `W1 + d β0 = - P`
    let W1 : ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X 1 :=
      (resX1Bd.f 1).hom ((((HA.cone (c.vArrow t h)).iCycles 0).hom W).1)
    let P1 : ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X 1 :=
      pushTot (c.subB.atlas t top) (c.data.valid t top) c.R
        (t := ⟨τ 0, hfi.1⟩) (s := ⟨top, le_refl _⟩) hlt (pointK x0) (pointK x1)
        (face_gen_hK (c.subB.atlas t top) x0 x1 h01) 1 (face_dim c t (τ 0) top hfi)
        (c.data.units t top) 0 1 (by norm_num)
        ((((virtualRel (closedA c.data t hfi.1) c.R (c.data.units t top)).res
          (fullSupport _) (pointK x0) (Set.subset_univ _)).f 0).hom
          (cornerComponentTop c t h τ hτ hc hfi.1 β))
    let D1 : ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X 1 :=
      (((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).d 0 1).hom
        ((resX1Bd.f 0).hom β0)
    have h3 : -W1 - (P1 + D1) = 0 := h2.symm
    have h4 := eq_of_sub_eq_zero h3
    rw [neg_eq_iff_eq_neg] at h4
    change W1 + D1 = -P1
    rw [h4, neg_add, neg_add_cancel_right]
  -- Now construct `Wx0` in `(HA.cone ((virtualBoundaryArrow ...).app (pointK x1))).cycles 0`!
  let C1 := HA.cone ((virtualBoundaryArrow (closedA c.data t (le_refl top)) c.R
    (c.data.units t top)).app (pointK x1))
  let resC := (HA.kCone (virtualBoundaryArrow (closedA c.data t (le_refl top)) c.R
    (c.data.units t top))).res (fullSupport _) (pointK x1) (Set.subset_univ _)
  let Wres : C1.cycles 0 := HomologicalComplex.cyclesMap resC 0 W
  let b_cone : C1.X (-1) :=
    ((-(resX1Bd.f 0).hom β0, 0) :
      ((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X ((-1) + 1) ×
      ((virtualRel (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).X (-1))
  let b_cyc : C1.cycles 0 := (C1.toCycles (-1) 0).hom b_cone
  let Wx0 : C1.cycles 0 := Wres + b_cyc
  refine ⟨Wx0, ?_, ?_⟩
  · -- First component of `iCycles 0 Wx0`
    have hWres : (C1.iCycles 0).hom Wres = (resC.f 0).hom (((HA.cone (c.vArrow t h)).iCycles 0).hom W) :=
      LongExact.iCycles_map resC 0 W
    have hbcyc : (C1.iCycles 0).hom b_cyc = (C1.d (-1) 0).hom b_cone :=
      ConcreteCategory.congr_hom (C1.toCycles_i (-1) 0) b_cone
    have hd_cone : ((C1.d (-1) 0).hom b_cone).1 =
        (((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).d 0 1).hom
          ((resX1Bd.f 0).hom β0) := by
      change ((HA.coneD _ (-1)).hom b_cone).1 = _
      rw [HA.coneD_apply]
      change HA.shiftSign c.R 1 •
        (((virtualBd (closedA c.data t (le_refl top)) c.R (c.data.units t top)).obj (pointK x1)).d 0 1).hom
          (-((resX1Bd.f 0).hom β0)) = _
      rw [HA.shiftSign_one, neg_one_smul, map_neg, neg_neg]
    rw [show Wx0 = Wres + b_cyc from rfl, map_add, Prod.fst_add, hWres, hbcyc, hd_cone]
    exact hEq
  · -- Homology class: `homologyπ 0 Wx0 = homologyπ 0 Wres = homologyMap resC 0 (homologyπ 0 W)`
    have hπ_res : (C1.homologyπ 0).hom Wres =
        (HomologicalComplex.homologyMap resC 0).hom (((HA.cone (c.vArrow t h)).homologyπ 0).hom W) :=
      (LongExact.map_π resC 0 W).symm
    have hπ_b : (C1.homologyπ 0).hom b_cyc = 0 := by
      change ((C1.toCycles (-1) 0 ≫ C1.homologyπ 0).hom b_cone) = 0
      rw [C1.toCycles_comp_homologyπ]
      rfl
    rw [map_add, hπ_res, hπ_b, add_zero]

end P1Algebra

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value
