import ImplicitAtlas.Specs.Full.FA.AugCornerClosure
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.RelAbs
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Presheaf
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ExtendPush.Main



open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.ExtendPush

section Empty

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt B.lab R)

private theorem partialRel_empty_subsingleton (I J : Finset ι) (q : ℤ) :
    Subsingleton (((partialRel B R I J).obj ⟨∅, isCompact_empty⟩).X q) := by
  have hs : (VA.supp B I J ⟨∅, isCompact_empty⟩)ᶜ = Set.univ := by
    rw [ImplicitAtlas.Full.VA.PartialPurity.supp_empty, Set.compl_empty]
  have hz : Limits.IsZero (HA.singularPair R (VA.supp B I J ⟨∅, isCompact_empty⟩)ᶜ) := by
    rw [hs]
    exact isZero_singularPair_univ R _
  have hC : ∀ n, Limits.IsZero ((twistedChains B R I J ⟨∅, isCompact_empty⟩).X n) := by
    intro n
    haveI : Subsingleton ((HA.singularPair R
        (VA.supp B I J ⟨∅, isCompact_empty⟩)ᶜ).X n) :=
      subsingleton_of_isZero'
        ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map_isZero hz)
    haveI : Subsingleton ((twistedChains B R I J ⟨∅, isCompact_empty⟩).X n) := by
      haveI := tensor_subsingleton_left (R := R)
        (M := (HA.singularPair R (VA.supp B I J ⟨∅, isCompact_empty⟩)ᶜ).X n)
        (N := Module.Dual R (GA.ObsLine B.lab Finset.univ R))
      refine ⟨fun a b => ?_⟩
      exact Subtype.ext (Subsingleton.elim
        (α := (HA.singularPair R (VA.supp B I J ⟨∅, isCompact_empty⟩)ᶜ).X n
          ⊗[R] Module.Dual R (GA.ObsLine B.lab Finset.univ R)) a.val b.val)
    exact ModuleCat.isZero_of_subsingleton _
  have hK : Limits.IsZero (((partialRel B R I J).obj ⟨∅, isCompact_empty⟩).X q) := by
    change Limits.IsZero (((twistedChains B R I J ⟨∅, isCompact_empty⟩).extend
      (chainIndex (d + (GA.dimE B.lab Finset.univ : ℤ)))).X q)
    rcases Classical.em (∃ n, (chainIndex (d + (GA.dimE B.lab Finset.univ : ℤ))).f n = q)
      with ⟨n, hn⟩ | hn
    · exact (hC n).of_iso
        ((twistedChains B R I J ⟨∅, isCompact_empty⟩).extendXIso _ hn)
    · exact HomologicalComplex.isZero_extend_X _ _ _ (fun n hn' => hn ⟨n, hn'⟩)
  exact subsingleton_of_isZero' hK

private theorem relFlagSum_empty_eq_zero (q : ℤ)
    (z : HA.flagSum (relDiagram B R h ⟨∅, isCompact_empty⟩) q) : z = 0 := by
  induction z using DirectSum.induction_on with
  | H_zero => rfl
  | H_basic p y =>
    have e : y = 0 := by
      induction y using DirectSum.induction_on with
      | H_zero => rfl
      | H_basic σ w =>
        haveI := partialRel_empty_subsingleton B R (σ 0) (σ (Fin.last p)) (q + (p : ℤ))
        have w0 : w = 0 := Subsingleton.elim (α :=
          ((partialRel B R (σ 0) (σ (Fin.last p))).obj
            ⟨∅, isCompact_empty⟩).X (q + (p : ℤ))) _ _
        rw [w0, map_zero]
      | H_plus a b ha hb => rw [ha, hb, add_zero]
    rw [e, map_zero]
  | H_plus a b ha hb => rw [ha, hb, add_zero]

private theorem relFlagSum_eq_zero_of_eq_empty {K : KSet X} (hK : K.1 = ∅) (q : ℤ)
    (z : HA.flagSum (relDiagram B R h K) q) : z = 0 := by
  have : K = ⟨∅, isCompact_empty⟩ := Subtype.ext hK
  subst this
  exact relFlagSum_empty_eq_zero B R h q z

end Empty

section Push

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : FA.CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P)

/-- A cochain pushed forward from the closed stratum `a'` vanishes at the points of the open
stratum `a > a'`. -/
private theorem res_pushOp_eq_zero {a' a : D.X.Strata t} (l : a' ≤ a) (hne : a' ≠ a)
    (x : ↥(VA.closedStratum (A.atlas t a).baseStrata ⟨a, le_refl a⟩))
    (hx : (A.atlas t a).baseStrata.level x.val = ⟨a, le_refl a⟩)
    (k m m' : ℤ)
    (hk : (A.atlas t a).baseStrata.dim ⟨a, le_refl a⟩ =
      (A.atlas t a).baseStrata.dim ⟨a', l⟩ + k) (e : m' = m + k)
    (v : HA.flagSum (stratumDiagram (A.atlas t a) (data.valid t a) R (data.units t a)
      (fullSupport _) ⟨a', l⟩) m) :
    (((virtualRel (closedA data t (le_refl a)) R (data.units t a)).res (fullSupport _)
        (pointK x) (Set.subset_univ _)).f m').hom
      (pushOp (A.atlas t a) (data.valid t a) R (data.units t a) (fullSupport _)
        (s := ⟨a', l⟩) (t := ⟨a, le_refl a⟩) l k hk m m' e v) = 0 := by
  have hsub : (pointK x).1 ⊆
      (closedK (A.atlas t a) (pointK x.val) ⟨a, le_refl a⟩).1 := by
    intro y hy
    have : y = x := hy
    subst this
    rfl
  have hfac : (virtualRel (closedA data t (le_refl a)) R (data.units t a)).res (fullSupport _)
      (pointK x) (Set.subset_univ _) =
      (virtualRel (closedA data t (le_refl a)) R (data.units t a)).res (fullSupport _)
        (closedK (A.atlas t a) (pointK x.val) ⟨a, le_refl a⟩) (Set.subset_univ _) ≫
      (virtualRel (closedA data t (le_refl a)) R (data.units t a)).res
        (closedK (A.atlas t a) (pointK x.val) ⟨a, le_refl a⟩) (pointK x) hsub :=
    ((virtualRel (closedA data t (le_refl a)) R (data.units t a)).res_comp _ _ _ _ _).symm
  rw [hfac]
  have hpush := pushOp_res (A.atlas t a) (data.valid t a) R (data.units t a)
    (K := fullSupport _) (L := pointK x.val) (Set.subset_univ _)
    (s := ⟨a', l⟩) (t := ⟨a, le_refl a⟩) l k hk m m' e v
  have hzero : HA.flagSumMap (strataRes (A.atlas t a) (data.valid t a) R (data.units t a)
      (K := fullSupport _) (L := pointK x.val) (Set.subset_univ _) ⟨a', l⟩) m v = 0 := by
    refine relFlagSum_eq_zero_of_eq_empty _ R _ ?_ m _
    refine Set.eq_empty_of_forall_not_mem fun y hy => ?_
    have hy' : y.val = x.val := hy
    have h1 := y.property
    change (A.atlas t a).baseStrata.level y.val ≤ ⟨a', l⟩ at h1
    rw [hy', hx] at h1
    exact hne (le_antisymm l h1)
  rw [hzero, map_zero] at hpush
  change (((virtualRel (closedA data t (le_refl a)) R (data.units t a)).res
      (closedK (A.atlas t a) (pointK x.val) ⟨a, le_refl a⟩) (pointK x) hsub).f m').hom
    (HA.flagSumMap (strataRes (A.atlas t a) (data.valid t a) R (data.units t a)
      (K := fullSupport _) (L := pointK x.val) (Set.subset_univ _) ⟨a, le_refl a⟩) m'
      (pushOp (A.atlas t a) (data.valid t a) R (data.units t a) (fullSupport _)
        (s := ⟨a', l⟩) (t := ⟨a, le_refl a⟩) l k hk m m' e v)) = 0
  rw [hpush, map_zero]

/-- The structure map raising the stratum from `a'` to `a`, enlarged to the atlas of `a`,
vanishes at the points of the open stratum `a`. -/
private theorem res_extend_relMap_eq_zero {a' a u : D.X.Strata t} (h : a' ≤ u) (i : a ≤ u)
    (l : a' ≤ a) (r : u ≤ u) (hne : a' ≠ a)
    (x : ↥(VA.closedStratum (A.atlas t a).baseStrata ⟨a, le_refl a⟩))
    (hx : (A.atlas t a).baseStrata.level x.val = ⟨a, le_refl a⟩)
    (m : ℤ) (y : (relTerm data t h).X m) :
    (((virtualRel (closedA data t (le_refl a)) R (data.units t a)).res (fullSupport _)
        (pointK x) (Set.subset_univ _)).f (m - (a.codim : ℤ))).hom
      (((extendMap data t (le_refl a) i).f (m - (a.codim : ℤ))).hom
        (((relMap data t h i l r).f m).hom y)) = 0 := by
  have hpm : pushMap data t l i = pushHom data t l i := by
    unfold pushMap
    rw [dif_neg hne]
  have main : ∀ w : (relTerm data t (l.trans i)).X m,
      (((virtualRel (closedA data t (le_refl a)) R (data.units t a)).res (fullSupport _)
          (pointK x) (Set.subset_univ _)).f (m - (a.codim : ℤ))).hom
        (((extendMap data t (le_refl a) i).f (m - (a.codim : ℤ))).hom
          (((pushHom data t l i).f m).hom w)) = 0 := by
    intro w
    have hp : ((pushHom data t l i).f m).hom w =
        pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
          (s := ⟨a', l.trans i⟩) (t := ⟨a, i⟩) l ((a'.codim : ℤ) - a.codim)
          (codim_dim t l i) (m - (a'.codim : ℤ)) (m - (a.codim : ℤ)) (by omega) w := rfl
    rw [hp]
    have key := push_extend data t l (le_refl a) i (m - (a'.codim : ℤ)) (m - (a.codim : ℤ))
      (by omega) w
    refine (congrArg (fun z => (((virtualRel (closedA data t (le_refl a)) R
      (data.units t a)).res (fullSupport _) (pointK x) (Set.subset_univ _)).f
      (m - (a.codim : ℤ))).hom z) key.symm).trans ?_
    exact res_pushOp_eq_zero data t l hne x hx _ _ _ _ _ _
  unfold relMap
  rw [hpm]
  exact main _

end Push


open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerClosure

private theorem flag_length_le {c : GeomContext} {t : FlowTriple c.P}
    {n : ℕ} (τ : BarFlag (c.F.X.Strata t) n) : n ≤ (τ 0).codim := by
  have bound : ∀ i : Fin (n + 1), (τ i).codim + i.val ≤ (τ 0).codim := by
    intro i
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hd := FModule.Strata.codim_strictAnti (τ.strictMono (Fin.castSucc_lt_succ j))
      simp only [Fin.val_succ, Fin.coe_castSucc] at ih ⊢
      omega
  have hb := bound (Fin.last n)
  simp only [Fin.val_last] at hb
  omega

private theorem eval_bdMap_zero (c : GeomContext) (t : FlowTriple c.P)
    {a' a b u : c.F.X.Strata t} (hτ : a' ≤ b) (hσ : a ≤ u)
    (l : a' ≤ a) (r : u ≤ b) (hr : b = u) (hne : a' ≠ a)
    (hn : ¬ IsTopPair a u)
    (x : ↥(closedStratum (c.subB.atlas t a).baseStrata ⟨a, le_refl _⟩))
    (hx : (c.subB.atlas t a).baseStrata.level x.val = ⟨a, le_refl _⟩)
    (m : ℤ) (y : (bdTerm c.data t hτ).X m) :
    (((bdMap c.data t hτ hσ l r ≫
      eqToHom (bdTerm_of_not c.data t hσ hn) ≫
      AugmentedFlow.shiftMap (pointMap c t hσ x) (a.codim : ℤ)).f m).hom y) = 0 := by
  subst b
  rw [bdMap, dif_neg hn]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact res_extend_relMap_eq_zero c.data t hτ hσ l r hne x hx m _

theorem support_proved : SupportStatement := by
  intro c t h p σ ht hc hn x hx τ j _ l r m y
  have hne : τ 0 ≠ σ 0 := by
    intro e
    have hb := flag_length_le (c := c) (t := t) τ
    rw [e, hc] at hb
    omega
  have hr : τ (Fin.last (p + 1)) = σ (Fin.last p) := by
    apply le_antisymm _ r
    rw [ht]
    exact FModule.Strata.le_top c.F.X t h _
  exact eval_bdMap_zero c t (τ.monotone (Fin.zero_le _)) (σ.monotone (Fin.zero_le _))
    l r hr hne hn x hx m y

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.ClosedValue
