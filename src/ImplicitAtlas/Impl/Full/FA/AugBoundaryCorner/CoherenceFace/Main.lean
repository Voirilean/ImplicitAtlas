import ImplicitAtlas.Specs.Full.FA.AugCornerCoherence
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConeScalar.Main

/-!
Iterated boundary orientations at corners commute with faces (Pardon arXiv:1309.2370v6,
(7.2.3), (7.2.5)): proof of `CornerCoherenceFaceStatement`.

The invariant carried down a saturated chain is a point value identity on the charts of the
atlases `A(σ,p,q)`: the transported orientation, read on the face chart, is the push forward of
the orientation read on the chart of `X`. At the top stratum it is `Pinned.face_value`; one step
down it follows from `Pinned.boundary_value` on both sides.
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace

open CategoryTheory TopologicalSpace Topology
open scoped DirectSum Classical TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient (LineIso)
open ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega

/-! ### Chains of strata -/

section Strata

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {t : FlowTriple P}

theorem elementary_of_codim {u v : D.X.Strata t} (h : u ≤ v) (hc : u.codim = v.codim + 1) :
    IsElementaryStep D u v := by
  have h' := (FlowFactors.le_iff_reflTransGen u.1 v.1).mp h
  have hc' : u.1.codim = v.1.codim + 1 := hc
  rcases Relation.ReflTransGen.cases_head h' with e | ⟨w, ⟨co, hco⟩, hw⟩
  · rw [e] at hc'
    omega
  · have h1 : w.codim + 1 = u.1.codim := FlowFactors.Coarsens.codim_elementary co hco
    have h2 : w ≤ v.1 := (FlowFactors.le_iff_reflTransGen w v.1).mpr hw
    have e : w = v.1 := by
      by_contra hne
      have h3 := FlowFactors.codim_strictAnti (lt_of_le_of_ne h2 hne)
      omega
    subst e
    exact ⟨co, hco⟩

theorem le_codim_head : ∀ (p : ℕ) (τ : BarFlag (D.X.Strata t) p), p ≤ (τ 0).codim
  | 0, _ => Nat.zero_le _
  | p + 1, τ => by
    have h1 := le_codim_head p ((Fin.succOrderEmb (p + 1)).trans τ)
    have h2 : τ 0 < τ (Fin.succ 0) := τ.strictMono (Fin.succ_pos 0)
    have h3 := FModule.Strata.codim_strictAnti h2
    have e : ((Fin.succOrderEmb (p + 1)).trans τ) 0 = τ (Fin.succ 0) := rfl
    rw [e] at h1
    omega

end Strata

/-! ### Maps of chart lines and obstruction lines -/

theorem heq_eqToHom_apply {M N : ModuleCat.{0} ℤ} (h : M = N) (x : M) :
    HEq ((eqToHom h).hom x) x := by
  subst h
  rfl

theorem homologyMap_heq_comp {C D E : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : C ⟶ D)
    (g : D ⟶ E) (h : C ⟶ E) (hh : f ≫ g = h) (n n' : ℕ) (hn : n = n') (a : C.homology n)
    (b : D.homology n') (hab : HEq ((HomologicalComplex.homologyMap f n).hom a) b) :
    HEq ((HomologicalComplex.homologyMap h n).hom a)
      ((HomologicalComplex.homologyMap g n').hom b) := by
  subst hn hh
  obtain rfl := eq_of_heq hab
  rw [HomologicalComplex.homologyMap_comp]
  rfl

section Lines

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  (A₁ : GA.Atlas X₁ ι₁ d₁) (A₂ : GA.Atlas X₂ ι₂ d₂) (A₃ : GA.Atlas X₃ ι₃ d₃)
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

theorem interiorLineMap_comp {y₁ : A₁.Regular I₁} {y₂ : A₂.Regular I₂} {y₃ : A₃.Regular I₃}
    (χ₁ : C(A₁.Regular I₁, A₂.Regular I₂)) (χ₂ : C(A₂.Regular I₂, A₃.Regular I₃))
    (χ : C(A₁.Regular I₁, A₃.Regular I₃)) (hc : χ = χ₂.comp χ₁)
    (h₁ : Set.MapsTo χ₁ {y₁}ᶜ {y₂}ᶜ) (h₂ : Set.MapsTo χ₂ {y₂}ᶜ {y₃}ᶜ)
    (h : Set.MapsTo χ {y₁}ᶜ {y₃}ᶜ) (b₁ : y₁.val ∉ A₁.charts.bd I₁)
    (b₂ : y₂.val ∉ A₂.charts.bd I₂) (b₃ : y₃.val ∉ A₃.charts.bd I₃)
    (n₁ : GA.regDim A₁ I₁ = GA.regDim A₂ I₂) (n₂ : GA.regDim A₂ I₂ = GA.regDim A₃ I₃)
    (n : GA.regDim A₁ I₁ = GA.regDim A₃ I₃) (m : GA.chartLine A₁ I₁ y₁ ℤ) :
    (interiorLineMap A₁ A₃ χ h b₁ b₃ n).hom m =
      (interiorLineMap A₂ A₃ χ₂ h₂ b₂ b₃ n₂).hom
        ((interiorLineMap A₁ A₂ χ₁ h₁ b₁ b₂ n₁).hom m) := by
  apply eq_of_heq
  unfold interiorLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom_apply _ _).trans ((heq_eqToHom_apply _ _).trans (HEq.trans ?_
    (HEq.symm ((heq_eqToHom_apply _ _).trans (heq_eqToHom_apply _ _)))))
  refine homologyMap_heq_comp
    (HA.pairMap ℤ ({y₁}ᶜ : Set (A₁.Regular I₁)) ({y₂}ᶜ : Set (A₂.Regular I₂)) χ₁ h₁)
    _ _ ?_ _ _ n₁ _ _ ?_
  · subst hc
    exact HA.pairMap_comp ℤ _ _ _ χ₁ χ₂ h₁ h₂
  · exact (HEq.symm ((heq_eqToHom_apply _ _).trans
      ((heq_eqToHom_apply _ _).trans (heq_eqToHom_apply _ _))))

theorem obsLineMap_comp {L₁ : GA.Labels.{0, 0} ι₁} {L₂ : GA.Labels.{0, 0} ι₂}
    {L₃ : GA.Labels.{0, 0} ι₃} (φ₁ : C(GA.E L₁ I₁, GA.E L₂ I₂))
    (φ₂ : C(GA.E L₂ I₂, GA.E L₃ I₃)) (φ : C(GA.E L₁ I₁, GA.E L₃ I₃)) (hc : φ = φ₂.comp φ₁)
    (h₁ : Set.MapsTo φ₁ {0}ᶜ {0}ᶜ) (h₂ : Set.MapsTo φ₂ {0}ᶜ {0}ᶜ) (h : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (n₁ : GA.dimE L₁ I₁ = GA.dimE L₂ I₂) (n₂ : GA.dimE L₂ I₂ = GA.dimE L₃ I₃)
    (n : GA.dimE L₁ I₁ = GA.dimE L₃ I₃) (w : GA.ObsLine L₁ I₁ ℤ) :
    (obsLineMap φ h n).hom w = (obsLineMap φ₂ h₂ n₂).hom ((obsLineMap φ₁ h₁ n₁).hom w) := by
  apply eq_of_heq
  unfold obsLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  refine (heq_eqToHom_apply _ _).trans (HEq.trans ?_ (heq_eqToHom_apply _ _).symm)
  refine homologyMap_heq_comp _ _ _ ?_ _ _ n₁ _ _ (heq_eqToHom_apply _ _).symm
  subst hc
  exact HA.pairMap_comp ℤ _ _ _ φ₁ φ₂ h₁ h₂

theorem obsLineMap_pushes {L₁ : GA.Labels.{0, 0} ι₁} {L₂ : GA.Labels.{0, 0} ι₂}
    (φ : C(GA.E L₁ I₁, GA.E L₂ I₂)) (h : Set.MapsTo φ {0}ᶜ {0}ᶜ)
    (n : GA.dimE L₁ I₁ = GA.dimE L₂ I₂) (w : GA.ObsLine L₁ I₁ ℤ) :
    PushesTo φ 0 0 (n := GA.dimE L₁ I₁) (m := GA.dimE L₂ I₂) w ((obsLineMap φ h n).hom w) := by
  intro h'
  unfold obsLineMap
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (heq_eqToHom_apply _ _).symm

end Lines

theorem tensor_transport {M N : Type} [AddCommGroup M] [AddCommGroup N] {iM : Module ℤ M}
    {iN : Module ℤ N} (F : M ≃+ N) (R : Type) [CommRing R] {g v : M} {r : R}
    (h : (1 : R) ⊗ₜ[ℤ] v = r ⊗ₜ[ℤ] g) : (1 : R) ⊗ₜ[ℤ] F v = r ⊗ₜ[ℤ] F g := by
  have := congrArg (LinearMap.lTensor R
    ({ toFun := F, map_add' := map_add F,
       map_smul' := fun n x => map_intCast_smul F ℤ ℤ n x } : M →ₗ[ℤ] N)) h
  simpa only [LinearMap.lTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk] using this

theorem exists_preimage_addHom {V M N : Type} [AddCommGroup V] [AddCommGroup M]
    [AddCommGroup N] {iV : Module ℤ V} {iM : Module ℤ M} {iN : Module ℤ N}
    {iH : Module ℤ (M →ₗ[ℤ] N)} (e : V ≃ₗ[ℤ] (M →ₗ[ℤ] N)) (f : M →+ N) :
    ∃ v, ∀ x, e v x = f x :=
  ⟨e.symm { toFun := f
            map_add' := map_add f
            map_smul' := fun n x => map_intCast_smul f ℤ ℤ n x },
    fun x => by
      rw [e.apply_symm_apply]
      rfl⟩

/-- The additive equivalence underlying an isomorphism of modules. -/
def isoAddEquiv {R : Type} [Ring R] {M N : ModuleCat.{0} R} (f : M ⟶ N) [IsIso f] : M ≃+ N where
  toFun x := f.hom x
  invFun y := (inv f).hom y
  left_inv x := congrArg (fun g : M ⟶ M => g.hom x) (IsIso.hom_inv_id f)
  right_inv y := congrArg (fun g : N ⟶ N => g.hom y) (IsIso.inv_hom_id f)
  map_add' a b := f.hom.map_add a b

/-! ### Footprints under restrictions -/

section Foot

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [DecidableEq ι]
  [DecidableEq κ] {labP : GA.Labels.{0, 0} κ} {labQ : GA.Labels.{0, 0} ι}
  {P : GA.PreAtlas X labP} {Q : GA.PreAtlas Y labQ} {r : κ → ι} {R : X → Y → Prop}
  {h : ∀ I : Finset κ, P.charts.space I ≃ₜ Q.charts.space (I.image r)}

theorem foot_of_empty (J : Finset ι) (y : Q.charts.space J) (K : Finset ι) (hK : K = ∅)
    (u : Q.charts.space K) (v : Q.charts.space ∅) (huv : HEq u v)
    (hf : GA.Foot Q.transitions ∅ J y v) : GA.Foot Q.transitions K J y u := by
  subst hK
  rw [eq_of_heq huv]
  exact hf

theorem foot_extend (hr : IsRestriction P Q r R h) (I : Finset κ) (y : P.charts.space I)
    (x : X) (x' : Y) (hR : R x x')
    (hf : GA.Foot Q.transitions ∅ (I.image r) (h I y) (Q.base x')) :
    GA.Foot P.transitions ∅ I y (P.base x) :=
  (hr.2.2.2.2.2.2.2.1 ∅ I y (P.base x)).2
    (foot_of_empty _ _ _ (Finset.image_empty r) _ _ (hr.2.2.2.2.2.2.2.2.2.2 x x' hR) hf)

theorem foot_image_iff (hr : IsRestriction P Q r R h) (I : Finset κ) (y : P.charts.space I)
    (x : X) (x' : Y) (hR : R x x') (K : Finset ι) (hK : K = I.image r)
    (z : Q.charts.space K) (hz : HEq z (h I y)) :
    GA.Foot P.transitions ∅ I y (P.base x) ↔ GA.Foot Q.transitions ∅ K z (Q.base x') := by
  subst hK
  rw [eq_of_heq hz]
  exact ⟨foot_restrict hr I y x x' hR, foot_extend hr I y x x' hR⟩

end Foot

/-! ### Transport of `RefValue` along a comparison of the reference charts -/

theorem refValue_transfer {Xs Z Z' ι μ μ' : Type} [TopologicalSpace Xs] [CompactSpace Xs]
    [T2Space Xs] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [TopologicalSpace Z']
    [CompactSpace Z'] [T2Space Z'] [DecidableEq ι] [Fintype ι] [DecidableEq μ] [DecidableEq μ']
    {d₀ d' e' : ℤ} (A₀ : GA.Atlas Xs ι d₀) (R : Type) [CommRing R] (pA : GA.Atlas Z μ d')
    (O : GA.OrientationSystem Z ℤ) (eA : GA.OrientationIdentification pA ℤ O)
    (pB : GA.Atlas Z' μ' e') (O' : GA.OrientationSystem Z' ℤ)
    (eB : GA.OrientationIdentification pB ℤ O') (f : ι → μ)
    (m : ∀ I : Finset ι, C(A₀.charts.space I, pA.charts.space (I.image f))) (fP : ι → μ')
    (mP : ∀ I : Finset ι, C(A₀.charts.space I, pB.charts.space (I.image fP))) (p : Z) (p' : Z')
    (F : ↥(O.fiber p) ≃+ ↥(O'.fiber p')) (v : ↥(O.fiber p)) (I : Finset ι) (y : A₀.Regular I)
    (hy : y.val ∉ A₀.charts.bd I) (w : GA.ObsLine A₀.lab I R) (c : GA.interiorLine A₀ I y R)
    (ψ : pA.Regular (I.image f) ≃ₜ pB.Regular (I.image fP))
    (φ : GA.E pA.lab (I.image f) ≃ₜ GA.E pB.lab (I.image fP)) (hφ0 : φ 0 = 0)
    (hd : GA.dimE pA.lab (I.image f) = GA.dimE pB.lab (I.image fP))
    (hn : GA.regDim pA (I.image f) = GA.regDim pB (I.image fP))
    (hbd : ∀ y', (ψ y').val ∈ pB.charts.bd (I.image fP) ↔ y'.val ∈ pA.charts.bd (I.image f))
    (hm : ∀ y' (u : A₀.charts.space I), y'.val = m I u → (ψ y').val = mP I u)
    (hmreg : ∀ u : A₀.Regular I, m I u.val ∈ pA.charts.reg (I.image f))
    (hfoot : ∀ y' : pA.Regular (I.image f),
      GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base p) ↔
        GA.Foot pB.transitions ∅ (I.image fP) (ψ y').val (pB.base p'))
    (hcoord : ∀ (z : GA.E pA.lab (I.image f)) (a : ↥I),
      HEq (φ z ⟨fP a.1, Finset.mem_image_of_mem fP a.2⟩)
        (z ⟨f a.1, Finset.mem_image_of_mem f a.2⟩))
    (hline : ∀ (y' : pA.Regular (I.image f))
      (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base p))
      (hf'' : GA.Foot pB.transitions ∅ (I.image fP) (ψ y').val (pB.base p'))
      (hy1 : y'.val ∉ pA.charts.bd (I.image f)) (hy2 : (ψ y').val ∉ pB.charts.bd (I.image fP))
      (hψ : Set.MapsTo (⟨ψ, ψ.continuous⟩ : C(_, _)) {y'}ᶜ {ψ y'}ᶜ)
      (hφ : Set.MapsTo (⟨φ, φ.continuous⟩ : C(_, _)) {0}ᶜ {0}ᶜ) (g : ↥(O.fiber p))
      (u : GA.ObsLine pA.lab (I.image f) ℤ),
      (interiorLineMap pA pB ⟨ψ, ψ.continuous⟩ hψ hy1 hy2 hn).hom
          (eA (I.image f) p y' hf' g u) =
        eB (I.image fP) p' (ψ y') hf'' (F g) ((obsLineMap ⟨φ, φ.continuous⟩ hφ hd).hom u)) :
    RefValue A₀ R pA O eA f m p ((1 : R) ⊗ₜ[ℤ] v) I y hy w c ↔
      RefValue A₀ R pB O' eB fP mP p' ((1 : R) ⊗ₜ[ℤ] F v) I y hy w c := by
  have hφm : Set.MapsTo (⟨φ, φ.continuous⟩ : C(_, _)) {0}ᶜ {0}ᶜ := fun z hz h => by
    have h' : φ z = 0 := h
    exact hz (φ.injective (h'.trans hφ0.symm))
  have hψm : ∀ y' : pA.Regular (I.image f),
      Set.MapsTo (⟨ψ, ψ.continuous⟩ : C(_, _)) {y'}ᶜ {ψ y'}ᶜ := fun y' z hz h =>
    hz (ψ.injective h)
  constructor
  · rintro ⟨g, r, hs, y', hy'm, hf', hy'bd, φ₀, hφ₀c, hφ₀m, hd₀, χ, hχm, hχ, hn₀, wz, cz, cR,
      heq, h1, h2, h3⟩
    have hy'bd' : (ψ y').val ∉ pB.charts.bd (I.image fP) := fun h => hy'bd ((hbd y').1 h)
    have hφ' : Set.MapsTo ((⟨φ, φ.continuous⟩ : C(_, _)).comp φ₀) {0}ᶜ {0}ᶜ := fun z hz =>
      hφm (hφ₀m hz)
    have hχ' : Set.MapsTo ((⟨ψ, ψ.continuous⟩ : C(_, _)).comp χ) {y}ᶜ {ψ y'}ᶜ := fun z hz =>
      hψm y' (hχ hz)
    refine ⟨F g, r, tensor_transport F R hs, ψ y', hm y' y.val hy'm, (hfoot y').1 hf', hy'bd',
      (⟨φ, φ.continuous⟩ : C(_, _)).comp φ₀, fun z a => (hcoord (φ₀ z) a).trans (hφ₀c z a),
      hφ', hd₀.trans hd, (⟨ψ, ψ.continuous⟩ : C(_, _)).comp χ,
      fun z => hm (χ z) z.val (hχm z), hχ', hn₀.trans hn, wz, cz, cR, ?_, h1, h2, h3⟩
    rw [interiorLineMap_comp A₀ pA pB χ ⟨ψ, ψ.continuous⟩ _ rfl hχ (hψm y') hχ' hy hy'bd hy'bd'
      hn₀ hn (hn₀.trans hn) cz, heq,
      hline y' hf' ((hfoot y').1 hf') hy'bd hy'bd' (hψm y') hφm g,
      ← obsLineMap_comp φ₀ ⟨φ, φ.continuous⟩ _ rfl hφ₀m hφm hφ' hd₀ hd (hd₀.trans hd) wz]
  · rintro ⟨g', r, hs, y'', hy''m, hf'', hy''bd, φ', hφ'c, hφ'm, hd', χ', hχ'm, hχ', hn', wz, cz,
      cR, heq, h1, h2, h3⟩
    obtain ⟨y', rfl⟩ := ψ.surjective y''
    have hy'bd : y'.val ∉ pA.charts.bd (I.image f) := fun h => hy''bd ((hbd y').2 h)
    have hψreg : ∀ z : A₀.Regular I, (ψ ⟨m I z.val, hmreg z⟩).val = mP I z.val := fun z =>
      hm _ z.val rfl
    have hy'm : y'.val = m I y.val := by
      have e : ψ y' = ψ ⟨m I y.val, hmreg y⟩ := Subtype.ext (hy''m.trans (hψreg y).symm)
      exact congrArg Subtype.val (ψ.injective e)
    set χ : C(A₀.Regular I, pA.Regular (I.image f)) :=
      (⟨ψ.symm, ψ.symm.continuous⟩ : C(_, _)).comp χ' with hχdef
    set φ₀ : C(GA.E A₀.lab I, GA.E pA.lab (I.image f)) :=
      (⟨φ.symm, φ.symm.continuous⟩ : C(_, _)).comp φ' with hφdef
    have hsqχ : χ' = (⟨ψ, ψ.continuous⟩ : C(_, _)).comp χ :=
      ContinuousMap.ext fun z => (ψ.apply_symm_apply (χ' z)).symm
    have hsqφ : φ' = (⟨φ, φ.continuous⟩ : C(_, _)).comp φ₀ :=
      ContinuousMap.ext fun z => (φ.apply_symm_apply (φ' z)).symm
    have hχval : ∀ z : A₀.Regular I, (χ z).val = m I z.val := fun z => by
      have e : ψ ⟨m I z.val, hmreg z⟩ = χ' z := Subtype.ext ((hψreg z).trans (hχ'm z).symm)
      show (ψ.symm (χ' z)).val = _
      rw [← e, ψ.symm_apply_apply]
    have hχm : Set.MapsTo χ {y}ᶜ {y'}ᶜ := fun z hz h => hχ' hz (by
      have h' : ψ.symm (χ' z) = y' := h
      show χ' z = ψ y'
      rw [← h']
      exact (ψ.apply_symm_apply (χ' z)).symm)
    have hφ₀m : Set.MapsTo φ₀ {0}ᶜ {0}ᶜ := fun z hz h => hφ'm hz (by
      have h' : φ.symm (φ' z) = 0 := h
      show φ' z = 0
      have e := congrArg φ h'
      rw [hφ0, φ.apply_symm_apply] at e
      exact e)
    have hs' : (1 : R) ⊗ₜ[ℤ] v = r ⊗ₜ[ℤ] F.symm g' := by
      have e : (1 : R) ⊗ₜ[ℤ] F.symm (F v) = r ⊗ₜ[ℤ] F.symm g' := tensor_transport F.symm R hs
      rwa [F.symm_apply_apply] at e
    refine ⟨F.symm g', r, hs', y', hy'm, (hfoot y').2 hf'', hy'bd, φ₀, ?_, hφ₀m,
      hd'.trans hd.symm, χ, hχval, hχm, hn'.trans hn.symm, wz, cz, cR, ?_, h1, h2, h3⟩
    · intro z a
      have e := hcoord (φ₀ z) a
      have e' : φ (φ₀ z) = φ' z := φ.apply_symm_apply (φ' z)
      rw [e'] at e
      exact e.symm.trans (hφ'c z a)
    · apply ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar.interiorLineMap_injective pA pB
        ⟨ψ, ψ.continuous⟩ (hψm y') hy'bd hy''bd hn ψ.isOpenEmbedding rfl
      rw [← interiorLineMap_comp A₀ pA pB χ ⟨ψ, ψ.continuous⟩ χ' hsqχ hχm (hψm y') hχ' hy hy'bd
        hy''bd (hn'.trans hn.symm) hn hn' cz, heq,
        hline y' ((hfoot y').2 hf'') hf'' hy'bd hy''bd (hψm y') hφm (F.symm g'),
        F.apply_symm_apply, ← obsLineMap_comp φ₀ ⟨φ, φ.continuous⟩ φ' hsqφ hφ₀m hφm hφ'm
        (hd'.trans hd.symm) hd hd' wz]

/-! ### The chart comparison of a face -/

section Face

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} (ident : CornerIdentification A)

/-- `L`, `φ` are the chart comparison of the face map on the charts `I`, `K`. -/
def IsFaceData {T X : FlowTriple P} (d : FaceDatum T X) (S : D.X.Strata X)
    {I : Finset (cornerIndex D A.index X S)}
    {K : Finset (cornerIndex D A.index T (faceStratum D.X d S))}
    (L : LineIso (A.atlas X S).atlas I (A.atlas T (faceStratum D.X d S)).atlas K)
    (φ : GA.E (A.atlas X S).atlas.lab I ≃ₜ GA.E (A.atlas T (faceStratum D.X d S)).atlas.lab K) :
    Prop :=
  (∀ y, HEq (L.chi y).val (ident.face d S I y.val)) ∧ φ 0 = 0 ∧
    GA.dimE (A.atlas T (faceStratum D.X d S)).atlas.lab K = GA.dimE (A.atlas X S).atlas.lab I ∧
    (∀ (w : GA.E (A.atlas X S).atlas.lab I) (a : ↥I) (b : ↥K),
      b.1 = faceIdx A.index d S a.1 → HEq (φ w b) (w a)) ∧
    (∀ y : (A.atlas X S).atlas.Regular I, ∃ E : GA.chartLine (A.atlas X S).atlas I y ℤ ≃+
      GA.chartLine (A.atlas T (faceStratum D.X d S)).atlas K (L.chi y) ℤ,
      ∀ v, L.line y v = E v)

theorem exists_faceData {T X : FlowTriple P} (d : FaceDatum T X) (S : D.X.Strata X)
    (I : Finset (cornerIndex D A.index X S))
    (K : Finset (cornerIndex D A.index T (faceStratum D.X d S)))
    (hK : K = I.image (faceIdx A.index d S)) :
    ∃ (L : LineIso (A.atlas X S).atlas I (A.atlas T (faceStratum D.X d S)).atlas K)
      (φ : GA.E (A.atlas X S).atlas.lab I ≃ₜ
        GA.E (A.atlas T (faceStratum D.X d S)).atlas.lab K),
      IsFaceData ident d S L φ ∧
      (∀ (y : (A.atlas X S).atlas.Regular I) (hb : y.val ∉ (A.atlas X S).atlas.charts.bd I)
        (hb' : (L.chi y).val ∉ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd K)
        (hχ : Set.MapsTo (⟨L.chi, L.chi.continuous⟩ : C(_, _)) {y}ᶜ {L.chi y}ᶜ)
        (hn : GA.regDim (A.atlas X S).atlas I =
          GA.regDim (A.atlas T (faceStratum D.X d S)).atlas K)
        (v : GA.chartLine (A.atlas X S).atlas I y ℤ),
        L.line y v = (interiorLineMap (A.atlas X S).atlas
          (A.atlas T (faceStratum D.X d S)).atlas ⟨L.chi, L.chi.continuous⟩ hχ hb hb' hn).hom v)
      := by
  subst hK
  have hr := ident.face_isRestriction d S
  let chi : (A.atlas X S).atlas.Regular I ≃ₜ
      (A.atlas T (faceStratum D.X d S)).atlas.Regular (I.image (faceIdx A.index d S)) :=
    (ident.face d S I).subtype (fun y => hr.2.2.2.2.2.1 I y)
  have hbd : ∀ y : (A.atlas X S).atlas.Regular I, y.val ∈ (A.atlas X S).atlas.charts.bd I ↔
      (chi y).val ∈ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
        (I.image (faceIdx A.index d S)) := fun y => hr.2.2.2.2.2.2.1 I y.val
  let beta : GA.BoundaryRegular (A.atlas X S).atlas I ≃ₜ
      GA.BoundaryRegular (A.atlas T (faceStratum D.X d S)).atlas
        (I.image (faceIdx A.index d S)) := chi.subtype (fun y => hbd y)
  have hcd : cornerDim D T (faceStratum D.X d S) = cornerDim D X S := by
    unfold cornerDim
    rw [vdim_face' d, codim_face' (D := D) d S]
    push_cast
    ring
  have hdim : GA.dimE (A.atlas T (faceStratum D.X d S)).atlas.lab
      (I.image (faceIdx A.index d S)) = GA.dimE (A.atlas X S).atlas.lab I :=
    ResolutionPullback.Orient.dimE_image _ _ (faceIdx A.index d S) hr.1 hr.2.1 I
  have hn : GA.regDim (A.atlas X S).atlas I =
      GA.regDim (A.atlas T (faceStratum D.X d S)).atlas (I.image (faceIdx A.index d S)) := by
    show (cornerDim D X S + (GA.dimE (A.atlas X S).atlas.lab I : ℤ)).toNat =
      (cornerDim D T (faceStratum D.X d S) +
        (GA.dimE (A.atlas T (faceStratum D.X d S)).atlas.lab
          (I.image (faceIdx A.index d S)) : ℤ)).toNat
    omega
  have hint : ∀ (y : (A.atlas X S).atlas.Regular I)
      (hb : y.val ∉ (A.atlas X S).atlas.charts.bd I),
      ∃ E : GA.chartLine (A.atlas X S).atlas I y ℤ ≃+
        GA.chartLine (A.atlas T (faceStratum D.X d S)).atlas (I.image (faceIdx A.index d S))
          (chi y) ℤ,
        ∀ (hb' : (chi y).val ∉ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
            (I.image (faceIdx A.index d S)))
          (hχ : Set.MapsTo (⟨chi, chi.continuous⟩ : C(_, _)) {y}ᶜ {chi y}ᶜ)
          (hn' : GA.regDim (A.atlas X S).atlas I = GA.regDim
            (A.atlas T (faceStratum D.X d S)).atlas (I.image (faceIdx A.index d S)))
          (v : GA.chartLine (A.atlas X S).atlas I y ℤ),
          E v = (interiorLineMap (A.atlas X S).atlas (A.atlas T (faceStratum D.X d S)).atlas
            ⟨chi, chi.continuous⟩ hχ hb hb' hn').hom v := by
    intro y hb
    have hb' : (chi y).val ∉ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
        (I.image (faceIdx A.index d S)) := fun h => hb ((hbd y).2 h)
    have hχ : Set.MapsTo (⟨chi, chi.continuous⟩ : C(_, _)) {y}ᶜ {chi y}ᶜ :=
      fun z hz h => hz (chi.injective h)
    have h1 : IsIso (HomologicalComplex.homologyMap
        (HA.pairMap ℤ ({y}ᶜ : Set ((A.atlas X S).atlas.Regular I)) ({chi y}ᶜ : Set _)
          ⟨chi, chi.continuous⟩ hχ) (GA.regDim (A.atlas X S).atlas I)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ ⟨chi, chi.continuous⟩
          chi.isOpenEmbedding y (chi y) rfl _ hχ)
    have h2 : IsIso (interiorLineMap (A.atlas X S).atlas (A.atlas T (faceStratum D.X d S)).atlas
        ⟨chi, chi.continuous⟩ hχ hb hb' hn) := by
      unfold interiorLineMap
      infer_instance
    exact ⟨isoAddEquiv (interiorLineMap (A.atlas X S).atlas (A.atlas T (faceStratum D.X d S)).atlas
      ⟨chi, chi.continuous⟩ hχ hb hb' hn), fun _ _ _ _ => rfl⟩
  have hbdy : ∀ (y : (A.atlas X S).atlas.Regular I)
      (hb : y.val ∈ (A.atlas X S).atlas.charts.bd I),
      ∃ E : GA.chartLine (A.atlas X S).atlas I y ℤ ≃+
        GA.chartLine (A.atlas T (faceStratum D.X d S)).atlas (I.image (faceIdx A.index d S))
          (chi y) ℤ,
        ∀ (hb' : (chi y).val ∈ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
            (I.image (faceIdx A.index d S))) (v : GA.chartLine (A.atlas X S).atlas I y ℤ),
          HEq (bdPart (chi y) hb' (E v))
            (HA.pointMap ℤ (⟨y, hb⟩ : GA.BoundaryRegular (A.atlas X S).atlas I)
              (⟨chi y, hb'⟩ : GA.BoundaryRegular (A.atlas T (faceStratum D.X d S)).atlas
                (I.image (faceIdx A.index d S))) (GA.regDim (A.atlas X S).atlas I - 1)
              ⟨beta, beta.continuous⟩ (fun z hz h => hz (beta.injective h))
              (bdPart y hb v)) := by
    intro y hb
    have hb' : (chi y).val ∈ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
        (I.image (faceIdx A.index d S)) := (hbd y).1 hb
    have hχ : Set.MapsTo (⟨beta, beta.continuous⟩ : C(_, _))
        {(⟨y, hb⟩ : GA.BoundaryRegular (A.atlas X S).atlas I)}ᶜ
        {(⟨chi y, hb'⟩ : GA.BoundaryRegular (A.atlas T (faceStratum D.X d S)).atlas
          (I.image (faceIdx A.index d S)))}ᶜ := fun z hz h => hz (beta.injective h)
    have h1 : IsIso (HomologicalComplex.homologyMap
        (HA.pairMap ℤ ({(⟨y, hb⟩ : GA.BoundaryRegular (A.atlas X S).atlas I)}ᶜ : Set _)
          ({(⟨chi y, hb'⟩ : GA.BoundaryRegular (A.atlas T (faceStratum D.X d S)).atlas
            (I.image (faceIdx A.index d S)))}ᶜ : Set _) ⟨beta, beta.continuous⟩ hχ)
        (GA.regDim (A.atlas X S).atlas I - 1)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr
        (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ ⟨beta, beta.continuous⟩
          beta.isOpenEmbedding _ _ rfl _ hχ)
    have h2 : IsIso (boundaryLineMap (A.atlas X S).atlas (A.atlas T (faceStratum D.X d S)).atlas
        ⟨beta, beta.continuous⟩ hb hb' hχ hn) := by
      unfold boundaryLineMap
      infer_instance
    refine ⟨isoAddEquiv (boundaryLineMap (A.atlas X S).atlas (A.atlas T (faceStratum D.X d S)).atlas
      ⟨beta, beta.continuous⟩ hb hb' hχ hn), fun _ v => ?_⟩
    show HEq (bdPart (chi y) hb' ((boundaryLineMap (A.atlas X S).atlas
      (A.atlas T (faceStratum D.X d S)).atlas ⟨beta, beta.continuous⟩ hb hb' hχ hn).hom v)) _
    unfold bdPart boundaryLineMap
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (heq_eqToHom_apply _ _).trans ((heq_eqToHom_apply _ _).trans (heq_eqToHom_apply _ _))
  have hE : ∀ y : (A.atlas X S).atlas.Regular I,
      ∃ E : GA.chartLine (A.atlas X S).atlas I y ℤ ≃+
        GA.chartLine (A.atlas T (faceStratum D.X d S)).atlas (I.image (faceIdx A.index d S))
          (chi y) ℤ,
        (∀ (hb : y.val ∈ (A.atlas X S).atlas.charts.bd I)
          (hb' : (chi y).val ∈ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
            (I.image (faceIdx A.index d S))) (v : GA.chartLine (A.atlas X S).atlas I y ℤ),
          HEq (bdPart (chi y) hb' (E v))
            (HA.pointMap ℤ (⟨y, hb⟩ : GA.BoundaryRegular (A.atlas X S).atlas I)
              (⟨chi y, hb'⟩ : GA.BoundaryRegular (A.atlas T (faceStratum D.X d S)).atlas
                (I.image (faceIdx A.index d S))) (GA.regDim (A.atlas X S).atlas I - 1)
              ⟨beta, beta.continuous⟩ (fun z hz h => hz (beta.injective h))
              (bdPart y hb v))) ∧
        (∀ (hb : y.val ∉ (A.atlas X S).atlas.charts.bd I)
          (hb' : (chi y).val ∉ (A.atlas T (faceStratum D.X d S)).atlas.charts.bd
            (I.image (faceIdx A.index d S)))
          (hχ : Set.MapsTo (⟨chi, chi.continuous⟩ : C(_, _)) {y}ᶜ {chi y}ᶜ)
          (hn' : GA.regDim (A.atlas X S).atlas I = GA.regDim
            (A.atlas T (faceStratum D.X d S)).atlas (I.image (faceIdx A.index d S)))
          (v : GA.chartLine (A.atlas X S).atlas I y ℤ),
          E v = (interiorLineMap (A.atlas X S).atlas (A.atlas T (faceStratum D.X d S)).atlas
            ⟨chi, chi.continuous⟩ hχ hb hb' hn').hom v) := by
    intro y
    by_cases hb : y.val ∈ (A.atlas X S).atlas.charts.bd I
    · obtain ⟨E, hE⟩ := hbdy y hb
      exact ⟨E, fun _ hb' v => hE hb' v, fun h => absurd hb h⟩
    · obtain ⟨E, hE⟩ := hint y hb
      exact ⟨E, fun h => absurd h hb, fun _ hb' hχ hn' v => hE hb' hχ hn' v⟩
  choose E hEbd hEint using hE
  obtain ⟨φ, hφ0, hdimφ, hφ⟩ := exists_obsIso (A.atlas X S).atlas.lab
    (A.atlas T (faceStratum D.X d S)).atlas.lab (faceIdx A.index d S) hr.1 hr.2.1 I
  let L : LineIso (A.atlas X S).atlas I (A.atlas T (faceStratum D.X d S)).atlas
      (I.image (faceIdx A.index d S)) :=
    { chi := chi
      beta := beta
      beta_val := fun _ => rfl
      bd := hbd
      dim := hn
      line := fun y v => E y v
      line_bd := fun y hb hb' v => hEbd y hb hb' v
      line_int := fun y hb hb' v => by
        have hχ : Set.MapsTo (⟨chi, chi.continuous⟩ : C(_, _)) {y}ᶜ {chi y}ᶜ :=
          fun z hz h => hz (chi.injective h)
        dsimp only
        rw [hEint y hb hb' hχ hn v]
        unfold intPart interiorLineMap
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        exact (heq_eqToHom_apply _ _).trans
          ((heq_eqToHom_apply _ _).trans (heq_eqToHom_apply _ _)) }
  exact ⟨L, φ, ⟨fun _ => HEq.rfl, hφ0, hdimφ, hφ, fun y => ⟨E y, fun _ => rfl⟩⟩,
    fun y hb hb' hχ hn' v => hEint y hb hb' hχ hn' v⟩

/-! ### The point value invariant -/

variable (c : CornerAtlas.CoherentOrientationCore A)

/-- `F` carries orientations of `X_{≤ S}` to orientations of the face stratum, compatibly with
the chart comparison of the face map on every chart coming from the top stratum. -/
def FacePoint {T X : FlowTriple P} (d : FaceDatum T X) (hX : D.X.Supp X) (S : D.X.Strata X)
    (u : CornerSpace D X S) (z : CornerSpace D T (faceStratum D.X d S))
    (F : (c.O X S).fiber u → (c.O T (faceStratum D.X d S)).fiber z) : Prop :=
  ∀ (J : Finset (cornerIndex D A.index X (FModule.Strata.top D.X X hX)))
    (I : Finset (cornerIndex D A.index X S)),
    I = J.image (restrIdx A.index (FModule.Strata.le_top D.X X hX S)) →
  ∀ (K : Finset (cornerIndex D A.index T (faceStratum D.X d S))),
    K = I.image (faceIdx A.index d S) →
  ∀ (L : LineIso (A.atlas X S).atlas I (A.atlas T (faceStratum D.X d S)).atlas K)
    (φ : GA.E (A.atlas X S).atlas.lab I ≃ₜ GA.E (A.atlas T (faceStratum D.X d S)).atlas.lab K),
    IsFaceData ident d S L φ →
  ∀ (y : (A.atlas X S).atlas.Regular I)
    (foot : GA.Foot (A.atlas X S).atlas.transitions ∅ I y.val ((A.atlas X S).atlas.base u))
    (foot₂ : GA.Foot (A.atlas T (faceStratum D.X d S)).atlas.transitions ∅ K (L.chi y).val
      ((A.atlas T (faceStratum D.X d S)).atlas.base z))
    (v : (c.O X S).fiber u) (w : GA.ObsLine (A.atlas X S).atlas.lab I ℤ)
    (w' : GA.ObsLine (A.atlas T (faceStratum D.X d S)).atlas.lab K ℤ),
    PushesTo (⟨φ, φ.continuous⟩ : C(_, _)) 0 0 (n := GA.dimE (A.atlas X S).atlas.lab I)
      (m := GA.dimE (A.atlas T (faceStratum D.X d S)).atlas.lab K) w w' →
    c.isOrientation T (faceStratum D.X d S) K z (L.chi y) foot₂ (F v) w' =
      L.line y (c.isOrientation X S I u y foot v w)

theorem facePoint_of_faceValue {T X : FlowTriple P} (d : FaceDatum T X) (hX : D.X.Supp X)
    (S : D.X.Strata X) (u : CornerSpace D X S) (z : CornerSpace D T (faceStratum D.X d S))
    (F : (c.O X S).fiber u → (c.O T (faceStratum D.X d S)).fiber z)
    (h : FaceValue c ident d S u z F) : FacePoint ident c d hX S u z F := by
  intro J I _ K hK L φ hD y foot foot₂ v w w' hw
  subst hK
  obtain ⟨hchi, hφ0, _, hφc, _⟩ := hD
  have H1 := h I y foot ⟨L.chi, L.chi.continuous⟩ L.chi.injective
    (fun y' => eq_of_heq (hchi y')) foot₂ ⟨φ, φ.continuous⟩
    ⟨φ.injective, hφ0, fun e a => hφc e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ v w w' hw
  have H2 := lineIso_germPush L y (c.isOrientation X S I u y foot v w)
  refine germPush_unique ⟨L.chi, L.chi.continuous⟩ L.chi.injective y ?_ _ _ _ H1 H2
  intro N hN
  obtain ⟨w₁, hw₁, hwb⟩ := interior_dense (A.atlas X S).atlas I y N hN
  exact ⟨w₁, hw₁, hwb, fun hh => hwb ((L.bd w₁).2 hh)⟩

theorem facePoint_step (hP : c.Pinned ident) {T X : FlowTriple P} (d : FaceDatum T X)
    (hX : D.X.Supp X) (S₀ S₁ : D.X.Strata X) (h : CornerAtlas.FaceIncidence X S₀ S₁)
    (hR : CornerAtlas.FaceIncidence T (faceStratum D.X d S₀) (faceStratum D.X d S₁))
    (x : D.X.obj X) (hx : (D.stratification X).level x ≤ S₀) (z : D.X.obj T)
    (hz : (D.stratification T).level z ≤ faceStratum D.X d S₀)
    (hzx : z = D.X.toFModuleData.faceMap d x)
    (F₁ : (c.O X S₁).fiber ⟨x, hx.trans h.1⟩ ≃+
      (c.O T (faceStratum D.X d S₁)).fiber ⟨z, hz.trans hR.1⟩)
    (hF₁ : FacePoint ident c d hX S₁ ⟨x, hx.trans h.1⟩ ⟨z, hz.trans hR.1⟩ F₁) :
    FacePoint ident c d hX S₀ ⟨x, hx⟩ ⟨z, hz⟩ (fun v =>
      c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz
        (F₁ ((c.boundaryIso X S₁ S₀ h x hx).symm v))) := by
  intro J I hI K hK L₀ φ₀ hD₀ y₀ foot foot₂ v w w' hw
  obtain ⟨I₁, hI₁⟩ : ∃ I₁ : Finset (cornerIndex D A.index X S₁),
      I₁ = J.image (restrIdx A.index (FModule.Strata.le_top D.X X hX S₁)) := ⟨_, rfl⟩
  have hII : I = I₁.image (restrIdx A.index h.1) := by
    rw [hI, hI₁, Finset.image_image]
    rfl
  subst hII
  have hKK : K = (I₁.image (faceIdx A.index d S₁)).image (restrIdx A.index hR.1) := by
    rw [hK, Finset.image_image, Finset.image_image]
    rfl
  subst hKK
  obtain ⟨L₁, φ₁, hD₁, -⟩ := exists_faceData ident d S₁ I₁ _ rfl
  obtain ⟨jX, jXinj, hjX⟩ := exists_faceBd ident X S₁ S₀ h I₁
  obtain ⟨jT, jTinj, hjT⟩ := exists_faceBd ident T (faceStratum D.X d S₁)
    (faceStratum D.X d S₀) hR (I₁.image (faceIdx A.index d S₁))
  -- the zero of the upper chart
  have foot₁ : GA.Foot (A.atlas X S₁).atlas.transitions ∅ I₁ (jX y₀).val.val
      ((A.atlas X S₁).atlas.base ⟨x, hx.trans h.1⟩) := by
    have hr := ident.restr_isRestriction X S₀ S₁ h.1
    have hx0 : (A.atlas X S₁).baseStrata.level ⟨x, hx.trans h.1⟩ ≤ ⟨S₀, h.1⟩ := by
      rw [A.baseStrata_eq]
      exact hx
    have e : ident.restr X S₀ S₁ h.1 I₁ ((ident.restr X S₀ S₁ h.1 I₁).symm y₀.val) = y₀.val :=
      (ident.restr X S₀ S₁ h.1 I₁).apply_symm_apply _
    have f3 : ∀ a, a = y₀.val → GA.Foot (A.atlas X S₀).atlas.transitions ∅
        (I₁.image (restrIdx A.index h.1)) a ((A.atlas X S₀).atlas.base ⟨x, hx⟩) :=
      fun a ha => ha ▸ foot
    have f2 := foot_extend hr I₁ ((ident.restr X S₀ S₁ h.1 I₁).symm y₀.val)
      ⟨⟨x, hx.trans h.1⟩, hx0⟩ ⟨x, hx⟩ rfl (f3 _ e)
    obtain ⟨hIJ, hy, he⟩ := f2
    rw [hjX]
    exact ⟨hIJ, hy, congrArg Subtype.val he⟩
  -- the two face maps commute with the boundary embeddings
  have sqv : ∀ z₀, (jT (L₀.chi z₀)).val.val = (L₁.chi (jX z₀).val).val := by
    intro z₀
    obtain ⟨y, hy⟩ : ∃ y, (ident.restr X S₀ S₁ h.1 I₁).symm z₀.val = y := ⟨_, rfl⟩
    have hzy : z₀.val = ident.restr X S₀ S₁ h.1 I₁ ⟨y.val, y.property⟩ := by
      rw [Subtype.coe_eta, ← hy]
      exact ((ident.restr X S₀ S₁ h.1 I₁).apply_symm_apply _).symm
    have hzlev : (A.atlas T (faceStratum D.X d S₁)).chartLevel
        (I₁.image (faceIdx A.index d S₁)) (ident.face d S₁ I₁ y.val) ≤
          ⟨faceStratum D.X d S₀, hR.1⟩ := by
      show ((A.atlas T (faceStratum D.X d S₁)).chartLevel
        (I₁.image (faceIdx A.index d S₁)) (ident.face d S₁ I₁ y.val)).1 ≤ faceStratum D.X d S₀
      rw [ident.face_level]
      exact faceStratum_mono D.X d y.property
    have key := ident.face_restr d S₀ S₁ h.1 I₁ y.val y.property hzlev
    have e : (L₀.chi z₀).val = ident.restr T (faceStratum D.X d S₀) (faceStratum D.X d S₁) hR.1
        (I₁.image (faceIdx A.index d S₁)) ⟨ident.face d S₁ I₁ y.val, hzlev⟩ := by
      apply eq_of_heq
      refine (hD₀.1 z₀).trans ?_
      rw [hzy]
      exact key
    have e₁ : (L₁.chi (jX z₀).val).val = ident.face d S₁ I₁ y.val := by
      have e₂ : (jX z₀).val.val = y.val := by rw [hjX, hy]
      rw [← e₂]
      exact eq_of_heq (hD₁.1 (jX z₀).val)
    rw [e₁, hjT, e]
    exact congrArg Subtype.val
      ((ident.restr T (faceStratum D.X d S₀) (faceStratum D.X d S₁) hR.1
        (I₁.image (faceIdx A.index d S₁))).symm_apply_apply
          ⟨ident.face d S₁ I₁ y.val, hzlev⟩)
  have sq : ∀ z₀, jT (L₀.chi z₀) = L₁.beta (jX z₀) := fun z₀ =>
    Subtype.ext (by
      rw [L₁.beta_val]
      exact Subtype.ext (sqv z₀))
  have foot₁T : GA.Foot (A.atlas T (faceStratum D.X d S₁)).atlas.transitions ∅
      (I₁.image (faceIdx A.index d S₁)) (L₁.chi (jX y₀).val).val
      ((A.atlas T (faceStratum D.X d S₁)).atlas.base ⟨z, hz.trans hR.1⟩) := by
    rw [eq_of_heq (hD₁.1 (jX y₀).val)]
    exact foot_restrict (ident.face_isRestriction d S₁) I₁ (jX y₀).val.val ⟨x, hx.trans h.1⟩
      ⟨z, hz.trans hR.1⟩ hzx foot₁
  have foot₁T' : GA.Foot (A.atlas T (faceStratum D.X d S₁)).atlas.transitions ∅
      (I₁.image (faceIdx A.index d S₁)) (jT (L₀.chi y₀)).val.val
      ((A.atlas T (faceStratum D.X d S₁)).atlas.base ⟨z, hz.trans hR.1⟩) := by
    rw [sqv]
    exact foot₁T
  -- the obstruction spaces
  have hrX := ident.restr_isRestriction X S₀ S₁ h.1
  have hrT := ident.restr_isRestriction T (faceStratum D.X d S₀) (faceStratum D.X d S₁) hR.1
  obtain ⟨φX, hφX0, hdimX, hφX⟩ := exists_obsIso (A.atlas X S₁).atlas.lab
    (A.atlas X S₀).atlas.lab (restrIdx A.index h.1) hrX.1 hrX.2.1 I₁
  obtain ⟨ψX, hψX⟩ := exists_obsLine _ _ I₁ (I₁.image (restrIdx A.index h.1)) φX hφX0 hdimX
  obtain ⟨φT, hφT0, hdimT, hφT⟩ := exists_obsIso (A.atlas T (faceStratum D.X d S₁)).atlas.lab
    (A.atlas T (faceStratum D.X d S₀)).atlas.lab (restrIdx A.index hR.1) hrT.1 hrT.2.1
    (I₁.image (faceIdx A.index d S₁))
  obtain ⟨ψT, hψT⟩ := exists_obsLine _ _ (I₁.image (faceIdx A.index d S₁))
    ((I₁.image (faceIdx A.index d S₁)).image (restrIdx A.index hR.1)) φT hφT0 hdimT
  have hφ₁m : Set.MapsTo (⟨φ₁, φ₁.continuous⟩ : C(_, _)) {0}ᶜ {0}ᶜ := fun e he h0 =>
    he (φ₁.injective (h0.trans hD₁.2.1.symm))
  set ψ₁ := (obsLineMap ⟨φ₁, φ₁.continuous⟩ hφ₁m hD₁.2.2.1.symm).hom with hψ₁def
  have hψ₁ : ∀ w₁, PushesTo (⟨φ₁, φ₁.continuous⟩ : C(_, _)) 0 0
      (n := GA.dimE (A.atlas X S₁).atlas.lab I₁)
      (m := GA.dimE (A.atlas T (faceStratum D.X d S₁)).atlas.lab
        (I₁.image (faceIdx A.index d S₁))) w₁ (ψ₁ w₁) := fun w₁ =>
    obsLineMap_pushes _ _ _ w₁
  have hsq : ∀ e, φ₀ (φX e) = φT (φ₁ e) := by
    intro e
    funext b
    obtain ⟨b₁, hb₁, hbb⟩ := Finset.mem_image.1 b.2
    obtain ⟨a, ha, haa⟩ := Finset.mem_image.1 hb₁
    have haI : restrIdx A.index h.1 a ∈ I₁.image (restrIdx A.index h.1) :=
      Finset.mem_image_of_mem _ ha
    have haK : faceIdx A.index d S₁ a ∈ I₁.image (faceIdx A.index d S₁) :=
      Finset.mem_image_of_mem _ ha
    have e1 : HEq (φ₀ (φX e) b) (e ⟨a, ha⟩) :=
      (hD₀.2.2.2.1 (φX e) ⟨_, haI⟩ b (by rw [← hbb, ← haa]; rfl)).trans
        (hφX e ⟨a, ha⟩ ⟨_, haI⟩ rfl)
    have e2 : HEq (φT (φ₁ e) b) (e ⟨a, ha⟩) :=
      (hφT (φ₁ e) ⟨_, haK⟩ b (by rw [← hbb, ← haa])).trans
        (hD₁.2.2.2.1 e ⟨a, ha⟩ ⟨_, haK⟩ rfl)
    exact eq_of_heq (e1.trans e2.symm)
  -- the two boundary laws and the upper value
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = (c.boundaryIso X S₁ S₀ h x hx).symm v := ⟨_, rfl⟩
  have HBX : ∀ (a' : (c.O X S₁).fiber ⟨x, hx.trans h.1⟩)
      (w₁ : GA.ObsLine (A.atlas X S₁).atlas.lab I₁ ℤ),
      GermBoundary jX y₀
        (c.isOrientation X S₀ _ ⟨x, hx⟩ y₀ foot (c.boundaryIso X S₁ S₀ h x hx a') (ψX w₁))
        (c.isOrientation X S₁ I₁ ⟨x, hx.trans h.1⟩ (jX y₀).val foot₁ a' w₁) := fun a' w₁ =>
    hP.boundary_value X S₁ S₀ h x hx I₁ y₀ foot jX jXinj hjX foot₁ ⟨φX, φX.continuous⟩
      ⟨φX.injective, hφX0, fun e a => hφX e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ a' w₁
      (ψX w₁) (hψX w₁)
  have HBT : ∀ w₁ : GA.ObsLine (A.atlas X S₁).atlas.lab I₁ ℤ,
      GermBoundary jT (L₀.chi y₀)
        (c.isOrientation T (faceStratum D.X d S₀) _ ⟨z, hz⟩ (L₀.chi y₀) foot₂
          (c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz (F₁ v₁))
          (ψT (ψ₁ w₁)))
        (c.isOrientation T (faceStratum D.X d S₁) _ ⟨z, hz.trans hR.1⟩ (jT (L₀.chi y₀)).val
          foot₁T' (F₁ v₁) (ψ₁ w₁)) := fun w₁ =>
    hP.boundary_value T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz
      (I₁.image (faceIdx A.index d S₁)) (L₀.chi y₀) foot₂ jT jTinj hjT foot₁T'
      ⟨φT, φT.continuous⟩
      ⟨φT.injective, hφT0, fun e a => hφT e a ⟨_, Finset.mem_image_of_mem _ a.2⟩ rfl⟩ (F₁ v₁)
      (ψ₁ w₁) (ψT (ψ₁ w₁)) (hψT _)
  have hdeg : GA.regDim (A.atlas X S₀).atlas (I₁.image (restrIdx A.index h.1)) =
      GA.regDim (A.atlas X S₁).atlas I₁ - 1 := by
    have r1 := ResolutionPullback.Orient.regDim_int (A.atlas X S₀).atlas _ y₀
    have r2 := ResolutionPullback.Orient.regDim_int (A.atlas X S₁).atlas I₁ (jX y₀).val
    have hcod : S₀.codim = S₁.codim + 1 := h.2.2
    have r3 : cornerDim D X S₀ = cornerDim D X S₁ - 1 := by
      unfold cornerDim
      rw [hcod]
      push_cast
      ring
    omega
  obtain ⟨E₀, hE₀'⟩ := hD₀.2.2.2.2 y₀
  -- the lower value, pulled back to the chart of `X`
  let Θ : GA.ObsLine (A.atlas X S₀).atlas.lab (I₁.image (restrIdx A.index h.1)) ℤ →+
      GA.ObsLine (A.atlas T (faceStratum D.X d S₀)).atlas.lab
        ((I₁.image (faceIdx A.index d S₁)).image (restrIdx A.index hR.1)) ℤ :=
    AddMonoidHom.mk' (fun w => ψT (ψ₁ (ψX.symm w))) (fun a b => by
      show ψT (ψ₁ (ψX.symm (a + b))) = ψT (ψ₁ (ψX.symm a)) + ψT (ψ₁ (ψX.symm b))
      rw [map_add ψX.symm, map_add ψ₁, map_add ψT])
  let Λ : GA.ObsLine (A.atlas X S₀).atlas.lab (I₁.image (restrIdx A.index h.1)) ℤ →+
      GA.chartLine (A.atlas X S₀).atlas (I₁.image (restrIdx A.index h.1)) y₀ ℤ :=
    AddMonoidHom.mk' (fun w => E₀.symm
      (c.isOrientation T (faceStratum D.X d S₀) _ ⟨z, hz⟩ (L₀.chi y₀) foot₂
        (c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz (F₁ v₁))
          (Θ w))) (fun a b => by
      dsimp only
      rw [map_add Θ, map_add, map_add])
  have hΛ : ∀ w, Λ w = E₀.symm
      (c.isOrientation T (faceStratum D.X d S₀) _ ⟨z, hz⟩ (L₀.chi y₀) foot₂
        (c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz (F₁ v₁))
          (Θ w)) := fun _ => rfl
  have HT : ∀ w₁ : GA.ObsLine (A.atlas X S₁).atlas.lab I₁ ℤ,
      GermBoundary jX y₀ (Λ (ψX w₁))
        (c.isOrientation X S₁ I₁ ⟨x, hx.trans h.1⟩ (jX y₀).val foot₁ v₁ w₁) := by
    intro w₁
    have ih := hF₁ J I₁ hI₁ _ rfl L₁ φ₁ hD₁ (jX y₀).val foot₁ foot₁T v₁ w₁ (ψ₁ w₁) (hψ₁ w₁)
    refine ResolutionPullback.Orient.germBoundary_transport L₀ L₁ jX jT sq hdeg y₀ _ _
      (c.isOrientation T (faceStratum D.X d S₁) _ ⟨z, hz.trans hR.1⟩ (jT (L₀.chi y₀)).val
        foot₁T' (F₁ v₁) (ψ₁ w₁)) ?_ ?_
    · exact (isOr_heq c T (faceStratum D.X d S₁) _ ⟨z, hz.trans hR.1⟩ _ _
        (Subtype.ext (sqv y₀)) foot₁T' foot₁T (F₁ v₁) (ψ₁ w₁)).trans (heq_of_eq ih)
    · have hΘ : Θ (ψX w₁) = ψT (ψ₁ w₁) := by
        show ψT (ψ₁ (ψX.symm (ψX w₁))) = _
        rw [ψX.symm_apply_apply]
      have e : L₀.line y₀ (Λ (ψX w₁)) =
          c.isOrientation T (faceStratum D.X d S₀) _ ⟨z, hz⟩ (L₀.chi y₀) foot₂
            (c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz (F₁ v₁))
            (ψT (ψ₁ w₁)) := by
        rw [hE₀', hΛ, E₀.apply_symm_apply, hΘ]
      rw [e]
      exact HBT w₁
  have hlam : ∀ w₀, c.isOrientation X S₀ _ ⟨x, hx⟩ y₀ foot v w₀ = Λ w₀ := by
    obtain ⟨a', ha⟩ : ∃ a', ∀ w₀, c.isOrientation X S₀ _ ⟨x, hx⟩ y₀ foot a' w₀ = Λ w₀ :=
      exists_preimage_addHom (c.isOrientation X S₀ _ ⟨x, hx⟩ y₀ foot) Λ
    obtain ⟨v₁', hb⟩ : ∃ v₁', c.boundaryIso X S₁ S₀ h x hx v₁' = a' :=
      ⟨_, LinearEquiv.apply_symm_apply _ _⟩
    have key : ∀ w₁, c.isOrientation X S₁ I₁ ⟨x, hx.trans h.1⟩ (jX y₀).val foot₁ v₁' w₁ =
        c.isOrientation X S₁ I₁ ⟨x, hx.trans h.1⟩ (jX y₀).val foot₁ v₁ w₁ := by
      intro w₁
      have H1 := HBX v₁' w₁
      rw [hb, ha] at H1
      exact germBoundary_unique jX jXinj y₀ _ _ _ H1 (HT w₁)
    have hv : v₁' = v₁ :=
      (c.isOrientation X S₁ I₁ ⟨x, hx.trans h.1⟩ (jX y₀).val foot₁).injective
        (DFunLike.ext _ _ key)
    have e : a' = v := by
      rw [← hb, hv, hv₁]
      exact LinearEquiv.apply_symm_apply _ _
    rw [← e]
    exact ha
  -- conclusion
  have hw' : w' = Θ w := by
    have p12 := hψX (ψX.symm w)
    rw [ψX.apply_symm_apply] at p12
    exact pushes_square ⟨φX, φX.continuous⟩ ⟨φ₀, φ₀.continuous⟩ ⟨φ₁, φ₁.continuous⟩
      ⟨φT, φT.continuous⟩ hsq φX.injective φ₀.injective φ₁.injective φT.injective 0 0 0 0 hφX0
      hD₀.2.1 hD₁.2.1 hφT0 hdimX (hD₁.2.2.1) (hD₀.2.2.1.trans hdimX) (ψX.symm w) w
      (ψ₁ (ψX.symm w)) w' (Θ w) p12 hw (hψ₁ _) (hψT _)
  have e : L₀.line y₀ (Λ w) =
      c.isOrientation T (faceStratum D.X d S₀) _ ⟨z, hz⟩ (L₀.chi y₀) foot₂
        (c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz (F₁ v₁))
        (Θ w) := by
    rw [hE₀', hΛ, E₀.apply_symm_apply]
  show c.isOrientation T (faceStratum D.X d S₀) _ ⟨z, hz⟩ (L₀.chi y₀) foot₂
      (c.boundaryIso T (faceStratum D.X d S₁) (faceStratum D.X d S₀) hR z hz
        (F₁ ((c.boundaryIso X S₁ S₀ h x hx).symm v))) w' =
    L₀.line y₀ (c.isOrientation X S₀ _ ⟨x, hx⟩ y₀ foot v w)
  rw [← hv₁, hw', hlam]
  exact e.symm

end Face

/-! ### Signs, casts and the induction along a chain -/

section Casts

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} (c : CornerAtlas.CoherentOrientationCore A)

theorem boundaryIso_heq (t : FlowTriple P) (s s' r r' : D.X.Strata t) (hs : s = r)
    (hs' : s' = r') (h : CornerAtlas.FaceIncidence t s' s)
    (h₂ : CornerAtlas.FaceIncidence t r' r) (x y : D.X.obj t) (hxy : x = y)
    (hx : (D.stratification t).level x ≤ s') (hy : (D.stratification t).level y ≤ r')
    (v : (c.O t s).fiber ⟨x, hx.trans h.1⟩) (w : (c.O t r).fiber ⟨y, hy.trans h₂.1⟩)
    (hvw : HEq v w) :
    HEq (c.boundaryIso t s s' h x hx v) (c.boundaryIso t r r' h₂ y hy w) := by
  subst hs hs' hxy
  obtain rfl := eq_of_heq hvw
  rfl

theorem zsmul_heq (t : FlowTriple P) (a b : D.X.Strata t) (h : a = b) (x : CornerSpace D t a)
    (y : CornerSpace D t b) (hxy : x.val = y.val) (v : (c.O t a).fiber x)
    (w : (c.O t b).fiber y) (hvw : HEq v w) (n : ℤ) : HEq (n • v) (n • w) := by
  subst h
  obtain rfl : x = y := Subtype.ext hxy
  obtain rfl := eq_of_heq hvw
  rfl

end Casts

/-- The orientation data of a geometric context, without the pinning. -/
abbrev core (c : GeomContext) : CornerAtlas.CoherentOrientationCore c.Atl.toCornerAtlas :=
  c.ω.toCoherentOrientationCore

theorem core_pinned (c : GeomContext) : (core c).Pinned c.Atl.identification := by
  have h := c.ω.pinned
  rw [c.ω.identification_eq] at h
  exact h

theorem cornerSection_zero_heq (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)
    (τ : BarFlag (c.F.X.Strata t) 0) (hτ : τ (Fin.last 0) = c.top t h)
    (x : CornerSpace c.F.toFlowCategoryDiagram t (τ 0))
    (x₀ : CornerSpace c.F.toFlowCategoryDiagram t (c.top t h)) (hx : x₀.val = x.val) :
    HEq (cornerSection c t h 0 τ hτ x) (c.ω.ω t h x₀) := by
  have gen : ∀ (s : c.F.X.Strata t) (e : s = c.top t h)
      (y : CornerSpace c.F.toFlowCategoryDiagram t s)
      (y₀ : CornerSpace c.F.toFlowCategoryDiagram t (c.top t h)), y₀.val = y.val →
      HEq ((e ▸ c.ω.ω t h : ∀ y : CornerSpace c.F.toFlowCategoryDiagram t s,
        ↥((c.ω.O t s).fiber y)) y) (c.ω.ω t h y₀) := by
    intro s e y y₀ hy
    subst e
    obtain rfl : y₀ = y := Subtype.ext hy
    rfl
  exact gen (τ 0) hτ x x₀ hx

theorem face_corner (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (hT : c.F.X.Supp T) (hX : c.F.X.Supp X) :
    ∀ (p : ℕ) (σ : BarFlag (c.F.X.Strata X) p) (hσ : σ (Fin.last p) = c.top X hX),
    (σ 0).codim = p →
    ∀ (σ' : BarFlag (c.F.X.Strata T) (p + 1)),
    (∀ k : Fin (p + 1), σ' k.castSucc = faceStratum c.F.X d (σ k)) →
    ∀ (hσ' : σ' (Fin.last (p + 1)) = c.top T hT) (x : c.F.X.obj X)
      (hx : (c.F.toFlowCategoryDiagram.stratification X).level x ≤ σ 0) (z : c.F.X.obj T)
      (hz : (c.F.toFlowCategoryDiagram.stratification T).level z ≤
        faceStratum c.F.X d (σ 0)),
    z = c.F.X.toFModuleData.faceMap d x →
    ∀ (z' : CornerSpace c.F.toFlowCategoryDiagram T (σ' 0)), z'.val = z →
    ∃ F : ((core c).O X (σ 0)).fiber ⟨x, hx⟩ ≃+
        ((core c).O T (faceStratum c.F.X d (σ 0))).fiber ⟨z, hz⟩,
      FacePoint c.Atl.identification (core c) d hX (σ 0) ⟨x, hx⟩ ⟨z, hz⟩ F ∧
      HEq (F (cornerSection c X hX p σ hσ ⟨x, hx⟩))
        ((-(SystemLift.eps T d.k.val)) • cornerSection c T hT (p + 1) σ' hσ' z')
  | 0, σ, hσ, _, σ', hface, hσ', x, hx, z, hz, hzx, z', hz' => by
    subst hzx
    obtain ⟨hp, hinc, F, hsign, hfv⟩ :=
      face_datum (core c) c.Atl.identification (core_pinned c) d hT hX (σ 0) hσ
    refine ⟨F ⟨x, hx⟩, facePoint_of_faceValue _ _ _ _ _ _ _ _ (hfv ⟨x, hx⟩), ?_⟩
    have htop : (c.F.toFlowCategoryDiagram.stratification X).level x ≤ c.top X hX :=
      hx.trans (FModule.Strata.le_top c.F.X X hX (σ 0))
    have h0 := hsign ⟨x, hx⟩ ⟨x, htop⟩ rfl (cornerSection c X hX 0 σ hσ ⟨x, hx⟩)
      (cornerSection_zero_heq c X hX σ hσ ⟨x, hx⟩ ⟨x, htop⟩ rfl)
    have h0' : σ' 0 = faceStratum c.F.X d (σ 0) := hface 0
    have h1' : σ' (Fin.succ 0) = c.top T hT := hσ'
    have h' : CornerAtlas.FaceIncidence T (σ' 0) (σ' (Fin.succ 0)) := by
      rw [h0', h1']
      exact hinc
    have hR : cornerSection c T hT (0 + 1) σ' hσ' z' =
        (core c).boundaryIso T (σ' (Fin.succ 0)) (σ' 0) h' z'.val z'.property
          (cornerSection c T hT 0 ((Fin.succOrderEmb (0 + 1)).trans σ') hσ'
            ⟨z'.val, z'.property.trans h'.1⟩) :=
      (core c).boundaryReadout T (σ' (Fin.succ 0)) (σ' 0) h' _ z'.val z'.property
    have hB : HEq ((core c).boundaryIso T (c.top T hT) (faceStratum c.F.X d (σ 0)) hinc
          (c.F.X.toFModuleData.faceMap d x) (hp ⟨x, hx⟩)
          (c.ω.ω T hT ⟨c.F.X.toFModuleData.faceMap d x, (hp ⟨x, hx⟩).trans hinc.1⟩))
        (cornerSection c T hT (0 + 1) σ' hσ' z') := by
      rw [hR]
      exact boundaryIso_heq (core c) T _ _ _ _ h1'.symm h0'.symm hinc h' _ _ hz'.symm _ _ _ _
        (cornerSection_zero_heq c T hT _ hσ' _ _ hz'.symm).symm
    have heps : SystemLift.eps T d.k.val =
        paritySign (((d.k : ℕ) : ℤ) + c.P.grade (c.Z.vertex T.σ) T.p) := rfl
    have hz₂ : (c.F.X.toFModuleData.faceMap d x) = z'.val := hz'.symm
    rcases paritySign_cases (((d.k : ℕ) : ℤ) + c.P.grade (c.Z.vertex T.σ) T.p) with he | he
    · have h1 := h0.1 he
      have hn : -(SystemLift.eps T d.k.val) = (-1 : ℤ) := by rw [heps, he]
      have e : F ⟨x, hx⟩ (cornerSection c X hX 0 σ hσ ⟨x, hx⟩) = (-1 : ℤ) •
          (core c).boundaryIso T (c.top T hT) (faceStratum c.F.X d (σ 0)) hinc
            (c.F.X.toFModuleData.faceMap d x) (hp ⟨x, hx⟩)
            (c.ω.ω T hT ⟨c.F.X.toFModuleData.faceMap d x, (hp ⟨x, hx⟩).trans hinc.1⟩) := by
        simp only [neg_smul, one_smul, neg_zsmul, one_zsmul]
        rw [← h1, neg_neg]
      rw [hn, e]
      exact zsmul_heq (core c) T _ _ h0'.symm _ _ hz₂ _ _ hB (-1)
    · have h1 := h0.2 he
      have hn : -(SystemLift.eps T d.k.val) = (1 : ℤ) := by rw [heps, he, neg_neg]
      have e : F ⟨x, hx⟩ (cornerSection c X hX 0 σ hσ ⟨x, hx⟩) = (1 : ℤ) •
          (core c).boundaryIso T (c.top T hT) (faceStratum c.F.X d (σ 0)) hinc
            (c.F.X.toFModuleData.faceMap d x) (hp ⟨x, hx⟩)
            (c.ω.ω T hT ⟨c.F.X.toFModuleData.faceMap d x, (hp ⟨x, hx⟩).trans hinc.1⟩) := by
        simp only [one_smul, one_zsmul]
        exact neg_inj.1 h1
      rw [hn, e]
      exact zsmul_heq (core c) T _ _ h0'.symm _ _ hz₂ _ _ hB 1
  | p + 1, σ, hσ, hcod, σ', hface, hσ', x, hx, z, hz, hzx, z', hz' => by
    let σ₁ : BarFlag (c.F.X.Strata X) p := (Fin.succOrderEmb (p + 1)).trans σ
    let σ₁' : BarFlag (c.F.X.Strata T) (p + 1) := (Fin.succOrderEmb (p + 1 + 1)).trans σ'
    have hσ₁ : σ₁ (Fin.last p) = c.top X hX := hσ
    have hle := le_codim_head p σ₁
    have hlt : σ 0 < σ₁ 0 := σ.strictMono (Fin.succ_pos 0)
    have hcl := FModule.Strata.codim_strictAnti hlt
    have hc₁ : (σ₁ 0).codim = p := by omega
    have h01 : CornerAtlas.FaceIncidence X (σ 0) (σ₁ 0) :=
      ⟨hlt.le, elementary_of_codim hlt.le (by omega), by omega⟩
    have hmono := faceStratum_mono c.F.X d hlt.le
    have hfc : ∀ s : c.F.X.Strata X, (faceStratum c.F.X d s).codim = s.codim + 1 := fun s =>
      codim_face' (D := c.F.toFlowCategoryDiagram) d s
    have hR : CornerAtlas.FaceIncidence T (faceStratum c.F.X d (σ 0))
        (faceStratum c.F.X d (σ₁ 0)) :=
      ⟨hmono, elementary_of_codim hmono (by rw [hfc, hfc]; omega), by rw [hfc, hfc]; omega⟩
    have hface₁ : ∀ k : Fin (p + 1), σ₁' k.castSucc = faceStratum c.F.X d (σ₁ k) := by
      intro k
      show σ' (k.castSucc).succ = faceStratum c.F.X d (σ k.succ)
      rw [Fin.succ_castSucc]
      exact hface k.succ
    have hσ'₁ : σ₁' (Fin.last (p + 1)) = c.top T hT := hσ'
    have h0' : σ' 0 = faceStratum c.F.X d (σ 0) := hface 0
    have h1' : σ' (Fin.succ 0) = faceStratum c.F.X d (σ₁ 0) := hface₁ 0
    have h' : CornerAtlas.FaceIncidence T (σ' 0) (σ' (Fin.succ 0)) := by
      rw [h0', h1']
      exact hR
    have hzl : (c.F.toFlowCategoryDiagram.stratification T).level z'.val ≤ σ₁' 0 := by
      show (c.F.toFlowCategoryDiagram.stratification T).level z'.val ≤ σ' (Fin.succ 0)
      rw [h1', hz']
      exact hz.trans hmono
    obtain ⟨F₁, hF₁, hs₁⟩ := face_corner c d hT hX p σ₁ hσ₁ hc₁ σ₁' hface₁ hσ'₁ x
      (hx.trans h01.1) z (hz.trans hmono) hzx ⟨z'.val, hzl⟩ hz'
    refine ⟨((core c).boundaryIso X (σ₁ 0) (σ 0) h01 x hx).toAddEquiv.symm.trans
      (F₁.trans ((core c).boundaryIso T _ _ hR z hz).toAddEquiv), ?_, ?_⟩
    · exact facePoint_step c.Atl.identification (core c) (core_pinned c) d hX (σ 0) (σ₁ 0) h01
        hR x hx z hz hzx F₁ hF₁
    · have hcs : cornerSection c X hX (p + 1) σ hσ ⟨x, hx⟩ =
          (core c).boundaryIso X (σ₁ 0) (σ 0) h01 x hx
            (cornerSection c X hX p σ₁ hσ₁ ⟨x, hx.trans h01.1⟩) :=
        (core c).boundaryReadout X (σ₁ 0) (σ 0) h01 _ x hx
      have hct : cornerSection c T hT (p + 1 + 1) σ' hσ' z' =
          (core c).boundaryIso T (σ' (Fin.succ 0)) (σ' 0) h' z'.val z'.property
            (cornerSection c T hT (p + 1) σ₁' hσ'₁ ⟨z'.val, hzl⟩) :=
        (core c).boundaryReadout T (σ' (Fin.succ 0)) (σ' 0) h' _ z'.val z'.property
      show HEq ((core c).boundaryIso T _ _ hR z hz (F₁
        (((core c).boundaryIso X (σ₁ 0) (σ 0) h01 x hx).symm
          (cornerSection c X hX (p + 1) σ hσ ⟨x, hx⟩)))) _
      rw [hcs, LinearEquiv.symm_apply_apply, hct]
      simp only [← map_smul, ← map_zsmul]
      exact boundaryIso_heq (core c) T _ _ _ _ h1'.symm h0'.symm hR h' z z'.val hz'.symm hz
        z'.property _ _ hs₁

/-! ### From the invariant to the reference charts of the sub-atlas -/

theorem incIdx_faceIdx (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (s : c.F.X.Strata X)
    (a : cornerIndex c.F.toFlowCategoryDiagram c.subB.index X s) :
    Resolution.incIdx c.e T (faceStratum c.F.X d s) (faceIdx c.subB.index d s a) =
      faceIdx c.Atl.index d s (Resolution.incIdx c.e X s a) := by
  refine ImplicitAtlas.Full.FA.ResolutionPullback.Atlas.cornerIndex_ext _ _ rfl (heq_of_eq ?_)
  have key : ∀ {t₁ t₂ : FlowTriple c.P} (h : t₁ = t₂) (x : c.subB.index t₁),
      (c.e t₂ (cast (congrArg c.subB.index h) x)).val =
        cast (congrArg c.Atl.index h) (c.e t₁ x).val := by
    intro t₁ t₂ h x
    subst h
    rfl
  exact key (a.1.1.triple_ofFace d).symm a.2

theorem isFaceValue_of (c : GeomContext) {T X : FlowTriple c.P} (d : FaceDatum T X)
    (hX : c.F.X.Supp X) (s : c.F.X.Strata X)
    (x : ↥(VA.closedStratum (c.subB.atlas X s).baseStrata ⟨s, le_refl s⟩))
    (hx : (c.subB.atlas X s).baseStrata.level x.val = ⟨s, le_refl s⟩)
    (x' : CornerSpace c.F.toFlowCategoryDiagram T (faceStratum c.F.X d s))
    (hx' : x'.val = c.F.X.toFModuleData.faceMap d x.val.val)
    (F : ((core c).O X s).fiber x.val ≃+ ((core c).O T (faceStratum c.F.X d s)).fiber x')
    (hF : FacePoint c.Atl.identification (core c) d hX s x.val x' F)
    (v : ((core c).O X s).fiber x.val) : IsFaceValue c d s x x' v (F v) := by
  have hlevx : (c.F.toFlowCategoryDiagram.stratification X).level x.val.val = s := by
    have key : ∀ y, ((c.subB.atlas X s).baseStrata.level y).val =
        (c.F.toFlowCategoryDiagram.stratification X).level y.val := fun y => by
      rw [c.subB.baseStrata_eq]
      rfl
    exact (key x.val).symm.trans (congrArg Subtype.val hx)
  have htop := FModule.Strata.le_top c.F.X X hX s
  obtain ⟨J, y, hy, hf⟩ := (c.subB.atlas X (FModule.Strata.top c.F.X X hX)).atlas.covering
    ⟨x.val.val, hlevx.le.trans htop⟩
  have hlev : (c.subB.atlas X (FModule.Strata.top c.F.X X hX)).chartLevel J y ≤ ⟨s, htop⟩ := by
    rw [ImplicitAtlas.Full.VA.StratumTotal.level_of_base
      (c.subB.atlas X (FModule.Strata.top c.F.X X hX)) J y _ hf, c.subB.baseStrata_eq]
    exact hlevx.le
  have hr := c.data.ident.restr_isRestriction X s (FModule.Strata.top c.F.X X hX) htop
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = c.data.ident.restr X s (FModule.Strata.top c.F.X X hX) htop J
      ⟨y, hlev⟩ := ⟨_, rfl⟩
  have hy₀reg : y₀ ∈ (c.subB.atlas X s).atlas.charts.reg
      (J.image (restrIdx c.subB.index htop)) := by
    rw [hy₀]
    exact (hr.2.2.2.2.2.1 J ⟨y, hlev⟩).1 hy
  have hx0 : (c.subB.atlas X (FModule.Strata.top c.F.X X hX)).baseStrata.level
      ⟨x.val.val, hlevx.le.trans htop⟩ ≤ ⟨s, htop⟩ := by
    rw [c.subB.baseStrata_eq]
    exact hlevx.le
  have hy₀foot : GA.Foot (c.subB.atlas X s).atlas.transitions ∅
      (J.image (restrIdx c.subB.index htop)) y₀ ((c.subB.atlas X s).atlas.base x.val) := by
    rw [hy₀]
    exact foot_restrict hr J ⟨y, hlev⟩ ⟨⟨x.val.val, hlevx.le.trans htop⟩, hx0⟩ x.val rfl
      (ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.foot_closed (A := c.subB) X
        (FModule.Strata.top c.F.X X hX) s htop ∅ J ⟨y, hlev⟩ _ hf)
  let yr : (closedA c.data X (le_refl s)).Regular (J.image (restrIdx c.subB.index htop)) :=
    ⟨⟨y₀, ((c.subB.atlas X s).chartLevel _ y₀).2⟩, hy₀reg⟩
  have hfoot : GA.Foot (closedA c.data X (le_refl s)).transitions ∅
      (J.image (restrIdx c.subB.index htop)) yr.val
      ((closedA c.data X (le_refl s)).base x) :=
    (ImplicitAtlas.Full.VA.StratumTotal.foot_closed (c.subB.atlas X s) (c.data.valid X s)
      ⟨s, le_refl s⟩ ∅ _ yr.val _).2 hy₀foot
  have hybd : yr.val ∉ (closedA c.data X (le_refl s)).charts.bd
      (J.image (restrIdx c.subB.index htop)) := by
    intro h
    change (c.subB.atlas X s).chartLevel _ y₀ < ⟨s, le_refl s⟩ at h
    rw [ImplicitAtlas.Full.VA.StratumTotal.level_of_base (c.subB.atlas X s) _ y₀ x.val hy₀foot,
      hx] at h
    exact lt_irrefl _ h
  refine ⟨_, yr, hfoot, hybd, fun fP mP hfP hmP w l => ?_⟩
  have hK : (J.image (restrIdx c.subB.index htop)).image fP =
      ((J.image (restrIdx c.subB.index htop)).image (Resolution.incIdx c.e X s)).image
        (faceIdx c.Atl.index d s) := by
    have e : (J.image (restrIdx c.subB.index htop)).image fP =
        (J.image (restrIdx c.subB.index htop)).image
          (faceIdx c.Atl.index d s ∘ Resolution.incIdx c.e X s) :=
      Finset.image_congr fun a _ => (hfP a).trans (incIdx_faceIdx c d s a)
    rw [e, ← Finset.image_image]
  have hI' : (J.image (restrIdx c.subB.index htop)).image (Resolution.incIdx c.e X s) =
      (J.image (Resolution.incIdx c.e X (FModule.Strata.top c.F.X X hX))).image
        (restrIdx c.Atl.index htop) := by
    rw [Finset.image_image, Finset.image_image]
    rfl
  obtain ⟨L, φ, hD, hint⟩ := exists_faceData c.Atl.identification d s _ _ hK
  refine refValue_transfer (closedA c.data X (le_refl s)) c.R (c.Atl.atlas X s).atlas
    ((core c).O X s) ((core c).isOrientation X s)
    (c.Atl.atlas T (faceStratum c.F.X d s)).atlas ((core c).O T (faceStratum c.F.X d s))
    ((core c).isOrientation T (faceStratum c.F.X d s)) (Resolution.incIdx c.e X s) _ fP mP x.val
    x' F v _ yr hybd w l L.chi φ hD.2.1 hD.2.2.1.symm L.dim (fun y' => (L.bd y').symm) ?_ ?_ ?_
    ?_ ?_
  · intro y' u hyu
    apply eq_of_heq
    refine (hD.1 y').trans (HEq.trans ?_ (hmP _ u).symm)
    rw [show y'.val = c.hc X s _ u.val from hyu]
    exact (c.hc_face d s _ u.val).symm
  · intro u
    exact ((c.restriction X s).2.2.2.2.2.1 _ u.val.val).1 u.property
  · intro y'
    exact foot_image_iff (c.Atl.identification.face_isRestriction d s) _ y'.val x.val x' hx' _ hK
      _ (hD.1 y')
  · intro e a
    exact hD.2.2.2.1 e ⟨_, Finset.mem_image_of_mem _ a.2⟩ ⟨fP a.1, Finset.mem_image_of_mem fP a.2⟩
      ((hfP a.1).trans (incIdx_faceIdx c d s a.1))
  · intro y' hf' hf'' hy1 hy2 hψ hφ g u
    have key := hF _ _ hI' _ hK L φ hD y' hf' hf'' g u
      ((obsLineMap ⟨φ, φ.continuous⟩ hφ hD.2.2.1.symm).hom u) (obsLineMap_pushes _ _ _ u)
    rw [hint y' hy1 hy2 hψ L.dim] at key
    exact key.symm

theorem cornerCoherenceFace : CornerCoherenceFaceStatement := by
  intro c T X d hT hX p σ hσ hcod σ' hface hσ' x hx x' z' hx' hz'
  obtain ⟨F, hF, hs⟩ := face_corner c d hT hX p σ hσ hcod σ' hface hσ' x.val.val x.val.property
    x'.val x'.property hx' z' hz'
  exact ⟨F (cornerSection c X hX p σ hσ x.val), hs,
    isFaceValue_of c d hX (σ 0) x hx x' hx' F hF _⟩

end ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace

/-- Iterated boundary orientations at corners commute with faces. -/
theorem proved : ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence.CornerCoherenceFaceStatement :=
  ImplicitAtlas.Full.FA.AugBoundaryCorner.CoherenceFace.cornerCoherenceFace

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceFace
end
