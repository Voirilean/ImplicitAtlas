import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.SStar.Extend
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

/-!
Compatibility of `s_*` (7.3.10) with the action of `H` on the augmented relative and obstruction
complexes (Pardon, arXiv:1309.2370v6, §7.3 (7.3.10), Def. 7.5.3).
-/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal (flagShift)
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.ResolutionPinning

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Helper lemmas for total-complex maps -/
private theorem actSStar_shiftMap_f_apply {C D : HA.ComplexOf R} (f : C ⟶ D) (k q : ℤ)
    (x : C.X (q - k)) :
    ((AugmentedFlow.shiftMap f k).f q).hom x = (f.f (q - k)).hom x := rfl

private theorem actSStar_totalMap_f_in {S : Type} [PartialOrder S] [Fintype S]
    {F G : HA.Diagram R S} (φ : HA.DiagramHom F G) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue F σ).X (q + (p : ℤ))) :
    ((HA.totalMap φ).f q).hom (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) σ
        (((φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom y)) := by
  change HA.flagSumMap φ q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]

private theorem actSStar_reindexTotal_f_in {S T : Type} [PartialOrder S] [Fintype S]
    [PartialOrder T] [Fintype T] (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T)
    (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue (comapDiagram φ hφ G) σ).X (q + (p : ℤ))) :
    ((reindexTotal φ hφ G).f q).hom
        (HA.flagSumIn (comapDiagram φ hφ G) p q
          (HA.flagIn (comapDiagram φ hφ G) p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) (pushFlag φ hφ σ) y) := by
  change reindexSum φ hφ G q _ = _
  rw [reindexSum_in, reindexColumn_in]

private theorem actSStar_totalUnshift_f_in {S : Type} [PartialOrder S] [Fintype S] (k : ℤ)
    (G : HA.Diagram R S) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue G σ).X (q - k + (p : ℤ))) :
    ((totalUnshift k G).f q).hom
        (HA.flagSumIn G p (q - k) (HA.flagIn G p (q - k + (p : ℤ)) σ y)) =
      HA.flagSumIn (shiftDiagram k G) p q (HA.flagIn (shiftDiagram k G) p (q + (p : ℤ)) σ
        (HA.castX (HA.flagValue G σ) (show q - k + (p : ℤ) = q + (p : ℤ) - k by omega) y)) :=
  flagShift_in G (shiftDiagram k G) k
    (fun a b h m m' _ => HA.castX (G.obj a b h) (show m = m' - k by omega))
    (q - k) q (by omega) p σ y

/-! ### Abstract total-complex commutation -/

private theorem total_sStar_act_comm
    {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
    (φ : S → T) (hφ : StrictMono φ) (a c : ℤ) (hac : c = a)
    (F G : HA.Diagram R S) (F' G' : HA.Diagram R T)
    (pX : HA.DiagramHom (shiftDiagram (-a) F) G)
    (pT : HA.DiagramHom (shiftDiagram (-c) F') G')
    (oA : HA.DiagramHom G (comapDiagram φ hφ G'))
    (rA : HA.DiagramHom F (comapDiagram φ hφ F'))
    (hterm : ∀ (s u : S) (h : s ≤ u),
      pX.app s u h ≫ oA.app s u h =
        AugmentedFlow.shiftMap (rA.app s u h) (-a) ≫
          eqToHom (congrArg (fun k : ℤ => shiftCx (-k) (F'.obj (φ s) (φ u) (hφ.monotone h)))
            hac.symm) ≫
          pT.app (φ s) (φ u) (hφ.monotone h)) :
    (totalUnshift (-a) F ≫ HA.totalMap pX) ≫ (HA.totalMap oA ≫ reindexTotal φ hφ G') =
      AugmentedFlow.shiftMap (HA.totalMap rA ≫ reindexTotal φ hφ F') (-a) ≫
        eqToHom (congrArg (fun k : ℤ => shiftCx (-k) (HA.totalDiagram F')) hac.symm) ≫
        (totalUnshift (-c) F' ≫ HA.totalMap pT) := by
  subst c
  simp only [eqToHom_refl, Category.id_comp] at hterm ⊢
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext F (q - -a) _ _ fun p σ y => ?_
  let τ : HA.BarFlag T p := pushFlag φ hφ σ
  have hσ : σ 0 ≤ σ (Fin.last p) := σ.monotone (Fin.zero_le _)
  have hτ : τ 0 ≤ τ (Fin.last p) := hφ.monotone hσ
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [actSStar_totalUnshift_f_in (-a) F q p σ y, actSStar_totalMap_f_in pX q p σ,
    actSStar_totalMap_f_in oA q p σ, actSStar_reindexTotal_f_in φ hφ G' q p σ]
  erw [actSStar_shiftMap_f_apply]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [actSStar_totalMap_f_in rA (q - -a) p σ y,
    actSStar_reindexTotal_f_in φ hφ F' (q - -a) p σ,
    actSStar_totalUnshift_f_in (-a) F' q p τ,
    actSStar_totalMap_f_in pT q p τ]
  refine congrArg (fun z => HA.flagSumIn G' p q (HA.flagIn G' p (q + (p : ℤ)) τ z)) ?_
  have hterm_q := congrArg (fun ψ => (ψ.f (q + (p : ℤ))).hom
    (HA.castX (F.obj (σ 0) (σ (Fin.last p)) hσ)
      (show q - -a + (p : ℤ) = q + (p : ℤ) - -a by omega) y))
    (hterm (σ 0) (σ (Fin.last p)) hσ)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hterm_q
  erw [actSStar_shiftMap_f_apply] at hterm_q
  refine hterm_q.trans ?_
  refine congrArg ((pT.app (φ (σ 0)) (φ (σ (Fin.last p))) hτ).f (q + (p : ℤ))).hom ?_
  have hcast : ∀ {C D : HA.ComplexOf R} (f : C ⟶ D) {m m' : ℤ} (hm : m = m') (z : C.X m),
      (f.f m').hom (HA.castX C hm z) = HA.castX D hm ((f.f m).hom z) := by
    intro C D f m m' hm z
    subst hm
    rfl
  exact hcast (rA.app (σ 0) (σ (Fin.last p)) hσ)
    (show q - -a + (p : ℤ) = q + (p : ℤ) - -a by omega) y

/-! ### Naturality of `virtualPush` along an `AtlasMap` -/

private theorem virtualPush_transport
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
    {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)
    (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (q m : ℤ) (hm : m = d + q) (hm' : m = e + q)
    (x : ((virtualRel P R hP).obj (fullSupport X)).X m) :
    ((VA.virtualPush Q R hQ).f q).hom
        (HA.castX ((virtualRel Q R hQ).obj (fullSupport Y)) hm'
          (((virtualTransport φ R hP hQ).f m).hom x)) =
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
        (((VA.virtualPush P R hP).f q).hom
          (HA.castX ((virtualRel P R hP).obj (fullSupport X)) hm x)) := by
  obtain rfl : d = e := φ.dim_eq
  subst hm
  refine LinearMap.congr_fun (f := ((VA.virtualPush Q R hQ).f q).hom ∘ₗ
      ((virtualTransport φ R hP hQ).f (d + q)).hom)
    (g := ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom ∘ₗ
      ((VA.virtualPush P R hP).f q).hom) (flagSum_ext _ _ _ _ ?_) x
  intro p σ y
  simp only [LinearMap.comp_apply]
  refine (congrArg ((VA.virtualPush Q R hQ).f q).hom
    (virtualTransport_flag φ hP hQ p (d + q) σ y)).trans ?_
  cases p with
  | succ p =>
    refine (virtualPush_positive Q R hQ q p _).trans ?_
    refine Eq.trans ?_ (congrArg
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
      (virtualPush_positive P R hP q p _)).symm
    exact (map_zero _).symm
  | zero =>
    let τ : HA.BarFlag (Finset κ) 0 := pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ
    refine (virtualPush_flag_zero Q hQ τ q _).trans ?_
    refine Eq.trans ?_ (congrArg
      ((vectorTransport (φ.fin Finset.univ Finset.univ φ.mem_univ) R).f q).hom
      (virtualPush_flag_zero P hP σ q y)).symm
    rw [map_smul]
    have hweight : transitionWeight Q.lab R hQ (τ 0) ∅ =
        transitionWeight P.lab R hP (σ 0) ∅ :=
      (transitionWeight_transport φ R hP hQ (σ 0) ∅ (φ.intervalEmb (σ 0)) ∅
        (φ.mem_intervalEmb _) (by simp)).symm
    rw [hweight]
    refine congrArg (fun z => transitionWeight P.lab R hP (σ 0) ∅ • z) ?_
    have hcast : ∀ {C D : HA.ComplexOf R} (f : C ⟶ D) {n n' : ℤ} (hn : n = n') (z : C.X n),
        HA.castX D hn ((f.f n).hom z) = (f.f n').hom (HA.castX C hn z) := by
      intro C D f n n' hn z
      subst hn
      rfl
    refine (congrArg ((VA.partialPush Q R (τ 0) (τ (Fin.last 0))).f q).hom
      (hcast (partialTransport φ (σ 0) (σ (Fin.last 0)) (φ.intervalEmb (σ 0))
        (φ.intervalEmb (σ (Fin.last 0))) (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) R)
        (show d + q + ((0 : ℕ) : ℤ) = d + q by simp) y)).trans ?_
    exact partialPush_transport φ (σ 0) (σ (Fin.last 0)) (φ.intervalEmb (σ 0))
      (φ.intervalEmb (σ (Fin.last 0))) (φ.mem_intervalEmb _) (φ.mem_intervalEmb _) q _

/-! ### Independence of the label isomorphism from the lower stratum `s` -/

private theorem actSStar_labelIso_eq
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (data : AugmentedFlow.AugmentationData subB R)
    {g : H} {t : FlowTriple P} {φ : ResolutionPinning.ChartActFamily data g t}
    (hφ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ)
    {s u : F.X.Strata t} (h : s ≤ u) :
    (φ s u h).toLabelIso = (φ u u le_rfl).toLabelIso := by
  have h1 : ∀ a, Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u)
      ((φ s u h).toLabelIso.idx a) = Atl.lift g t u (Resolution.incIdx e t u a) := hφ.idx s u h
  have h2 : ∀ a, Resolution.incIdx e (F.gen.triple g t) (F.strataAct g u)
      ((φ u u le_rfl).toLabelIso.idx a) = Atl.lift g t u (Resolution.incIdx e t u a) :=
    hφ.idx u u le_rfl
  have h3 : ∀ a x, HEq ((φ s u h).toLabelIso.gam a x) x := hφ.gam s u h
  have h4 : ∀ a x, HEq ((φ u u le_rfl).toLabelIso.gam a x) x := hφ.gam u u le_rfl
  have h5 : ∀ a v, HEq ((φ s u h).toLabelIso.obs a v) v := hφ.obs s u h
  have h6 : ∀ a v, HEq ((φ u u le_rfl).toLabelIso.obs a v) v := hφ.obs u u le_rfl
  generalize (φ s u h).toLabelIso = a at h1 h3 h5 ⊢
  generalize (φ u u le_rfl).toLabelIso = b at h2 h4 h6 ⊢
  obtain ⟨idx, gam, obs, oa⟩ := a
  obtain ⟨idx', gam', obs', oa'⟩ := b
  have ei : idx = idx' := Equiv.ext fun x =>
    ActChart.incIdx_injective Atl B subB e _ _ ((h1 x).trans (h2 x).symm)
  subst ei
  have eg : gam = gam' := funext fun x => MulEquiv.ext fun y =>
    eq_of_heq ((h3 x y).trans (h4 x y).symm)
  subst eg
  have eo : obs = obs' := funext fun x => ContinuousLinearEquiv.ext <| funext fun v =>
    eq_of_heq ((h5 x v).trans (h6 x v).symm)
  subst eo
  rfl

private theorem actSStar_cast_shift_eqToHom (C : HA.ComplexOf R)
    {v₁ v₂ : ℤ} (hv : v₂ = v₁) {c₁ c₂ : ℕ} (hc : c₂ = c₁)
    {d : ℤ} (hd₁ : d = v₁ - (c₁ : ℤ))
    (q : ℤ) (y : C.X (q - -v₁ - (c₁ : ℤ))) :
    ((C.XIsoOfEq (show q - -v₂ - (c₂ : ℤ) = d + q by omega)).hom.hom
      (((eqToHom (congrArg (fun k : ℤ => shiftCx (-k) (shiftCx (c₂ : ℤ) C)) hv.symm)).f q).hom
        (((eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ) C) hc.symm)).f (q - -v₁)).hom y))) =
      HA.castX C (show q - -v₁ - (c₁ : ℤ) = d + q by omega) y := by
  subst hv hc
  simp only [eqToHom_refl, HomologicalComplex.id_f, ModuleCat.id_apply]
  rfl

/-! ### Term-level compatibility -/

private theorem act_pushApp
    {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (data : AugmentedFlow.AugmentationData subB R)
    {g : H} {t : FlowTriple P} {φ : ResolutionPinning.ChartActFamily data g t}
    (hφ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ)
    {s u : F.X.Strata t} (h : s ≤ u) :
    pushApp data t h ≫ obsActApp data φ u =
      AugmentedFlow.shiftMap (relActApp Atl data φ s u h) (-t.vdim) ≫
        eqToHom (congrArg (fun k : ℤ => shiftCx (-k)
            (relTerm data (F.gen.triple g t) (F.strataAct_mono g h)))
          (ResolutionPinning.vdim_act g t).symm) ≫
        pushApp data (F.gen.triple g t) (F.strataAct_mono g h) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have hv : (F.gen.triple g t).vdim = t.vdim := ResolutionPinning.vdim_act g t
  have hcod : (F.strataAct g s).codim = s.codim := codim_strataAct Atl g t s
  have d₀ : (subB.atlas t u).baseStrata.dim ⟨s, h⟩ = t.vdim - (s.codim : ℤ) := by
    rw [subB.baseStrata_eq]
    exact F.toFlowCategoryDiagram.stratification_dim t s
  have d₁ : (subB.atlas (F.gen.triple g t) (F.strataAct g u)).baseStrata.dim
      ⟨F.strataAct g s, F.strataAct_mono g h⟩ =
      (F.gen.triple g t).vdim - ((F.strataAct g s).codim : ℤ) := by
    rw [subB.baseStrata_eq]
    exact F.toFlowCategoryDiagram.stratification_dim (F.gen.triple g t) (F.strataAct g s)
  have hlab : (φ s u h).toLabelIso = (φ u u le_rfl).toLabelIso :=
    actSStar_labelIso_eq Atl B subB e hc data hφ h
  have hobs : obsActApp data φ u =
      vectorTransport ((φ s u h).fin Finset.univ Finset.univ (φ s u h).mem_univ) R := by
    unfold obsActApp
    exact congrArg (fun ψ : LabelIso _ _ =>
      vectorTransport (ψ.fin Finset.univ Finset.univ (fun _ => by simp)) R) hlab.symm
  rw [hobs]
  change ((vectorTransport ((φ s u h).fin Finset.univ Finset.univ (φ s u h).mem_univ) R).f q).hom
      (((VA.virtualPush (closedA data t h) R (data.units t u)).f q).hom
        (HA.castX (relV data t h)
          (show q - -t.vdim - (s.codim : ℤ) =
            (subB.atlas t u).baseStrata.dim ⟨s, h⟩ + q by omega) x)) =
    ((VA.virtualPush (closedA data (F.gen.triple g t) (F.strataAct_mono g h)) R
        (data.units (F.gen.triple g t) (F.strataAct g u))).f q).hom
      (((relV data (F.gen.triple g t) (F.strataAct_mono g h)).XIsoOfEq
          (show q - -(F.gen.triple g t).vdim - ((F.strataAct g s).codim : ℤ) =
            (subB.atlas (F.gen.triple g t) (F.strataAct g u)).baseStrata.dim
              ⟨F.strataAct g s, F.strataAct_mono g h⟩ + q by omega)).hom.hom
        (((eqToHom (congrArg (fun k : ℤ => shiftCx (-k)
              (shiftCx ((F.strataAct g s).codim : ℤ)
                (relV data (F.gen.triple g t) (F.strataAct_mono g h)))) hv.symm)).f q).hom
          (((eqToHom (congrArg (fun k : ℕ => shiftCx (k : ℤ)
                (relV data (F.gen.triple g t) (F.strataAct_mono g h))) hcod.symm)).f
              (q - -t.vdim)).hom
            (((virtualTransport (φ s u h) R (data.units t u)
                (data.units (F.gen.triple g t) (F.strataAct g u))).f
                (q - -t.vdim - (s.codim : ℤ))).hom x))))
  rw [actSStar_cast_shift_eqToHom (relV data (F.gen.triple g t) (F.strataAct_mono g h))
    hv hcod (by omega) q _]
  exact (virtualPush_transport (φ s u h) (data.units t u)
    (data.units (F.gen.triple g t) (F.strataAct g u)) q (q - -t.vdim - (s.codim : ℤ))
    (by omega) (by omega) x).symm

/-! ### Main theorem (`actSStar`) -/

theorem actSStar :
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
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    (g : H) (t : FlowTriple P)
    (φ : ResolutionPinning.ChartActFamily data g t)
      (_ : ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ)
    (nR : ResolutionPinning.RelActNatural Atl data φ)
    (nO : ResolutionPinning.ObsActNatural data φ),
    AugmentedFlow.sStar (pc t) (coh t) (oc t) ≫ ResolutionPinning.obsActOf Atl data oc φ nO =
      AugmentedFlow.shiftMap (ResolutionPinning.relActOf Atl data coh φ nR) (-t.vdim) ≫
        eqToHom (congrArg (fun k : ℤ => AugmentedFlow.shiftCx (-k)
          (AugmentedFlow.augRel (coh (F.gen.triple g t))))
          (ResolutionPinning.vdim_act g t).symm) ≫
        AugmentedFlow.sStar (pc (F.gen.triple g t)) (coh (F.gen.triple g t))
          (oc (F.gen.triple g t)) := by
  intro Z P H _ F Atl B _ subB _ e hc _ _ R _ data _ _ _ _ coh oc pc g t φ hφ nR nO
  unfold AugmentedFlow.sStar ResolutionPinning.obsActOf ResolutionPinning.relActOf
  exact total_sStar_act_comm (F.strataAct g) (strataAct_strictMono Atl g t)
    t.vdim (F.gen.triple g t).vdim (ResolutionPinning.vdim_act g t)
    (relDiag (coh t)) (obsDiag (oc t))
    (relDiag (coh (F.gen.triple g t))) (obsDiag (oc (F.gen.triple g t)))
    (pushHomDiag (pc t) (coh t) (oc t))
    (pushHomDiag (pc (F.gen.triple g t)) (coh (F.gen.triple g t)) (oc (F.gen.triple g t)))
    { app := fun _ b _ => obsActApp data φ b
      naturality := fun _ _ _ r => nO _ _ r }
    { app := fun a b h => relActApp Atl data φ a b h
      naturality := fun h i l r => nR _ _ _ _ h i l r }
    fun s u h => act_pushApp Atl B subB e hc data hφ h

end ImplicitAtlas.Full.FA.AugmentedCoherence
