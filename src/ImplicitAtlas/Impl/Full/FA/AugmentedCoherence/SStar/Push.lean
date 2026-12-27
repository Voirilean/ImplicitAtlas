import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction

/-!
The maps (4.2.12) on the terms of the augmented complexes commute with the pushforward between
closed strata (Pardon, arXiv:1309.2370v6, (7.3.10)).
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-! ### Flags -/

theorem flagSum_ext {T : Type} [PartialOrder T] [Fintype T] (F : HA.Diagram R T) (q : ℤ)
    {M : Type} [AddCommGroup M] [Module R M] (f g : HA.flagSum F q →ₗ[R] M)
    (H : ∀ (p : ℕ) (σ : HA.BarFlag T p) (x : (HA.flagValue F σ).X (q + (p : ℤ))),
      f (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
        g (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x))) : f = g := by
  refine DirectSum.linearMap_ext R fun p => ?_
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => ?_
  exact H p σ x

theorem flagShift_in {T : Type} [PartialOrder T] [Fintype T] (F G : HA.Diagram R T) (k : ℤ)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (p : ℕ) (σ : HA.BarFlag T p)
    (x : (HA.flagValue F σ).X (q + (p : ℤ))) :
    flagShift F G k f q q' hq (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ x)) =
      HA.flagSumIn G p q' (HA.flagIn G p (q' + (p : ℤ)) σ
        (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
          (by omega) x)) := by
  simp only [flagShift, HA.flagSumIn, HA.flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

theorem eq_vertexFlag {T : Type} [PartialOrder T] (σ : HA.BarFlag T 0) :
    σ = HA.vertexFlag (σ 0) := by
  refine DFunLike.ext _ _ fun i => ?_
  obtain rfl : i = 0 := Fin.eq_zero i
  rfl

/-! ### The projection on vertices -/

section Vertex

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (h : GA.UnitsAt A.lab R)

theorem virtualPush_flag_vertex (I : Finset ι) (q : ℤ)
    (x : (HA.flagValue (relDiagram A R h (fullSupport X)) (HA.vertexFlag I)).X
      (d + q + ((0 : ℕ) : ℤ))) :
    ((VA.virtualPush A R h).f q).hom (HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + q)
        (HA.flagIn (relDiagram A R h (fullSupport X)) 0 (d + q + ((0 : ℕ) : ℤ))
          (HA.vertexFlag I) x)) =
      transitionWeight A.lab R h I ∅ •
        ((VA.partialPush A R I I).f q).hom (HA.castX ((partialRel A R I I).obj (fullSupport X))
          (show d + q + ((0 : ℕ) : ℤ) = d + q by simp) x) := by
  have H := congrArg (fun φ => (φ.f q).hom (HA.castX ((partialRel A R I I).obj (fullSupport X))
    (show d + q + ((0 : ℕ) : ℤ) = d + q by simp) x)) (virtualPush_vertex A R h I)
  have e : HA.castX (HA.flagValue (relDiagram A R h (fullSupport X)) (HA.vertexFlag I))
      (show d + q = d + q + ((0 : ℕ) : ℤ) by simp)
      (HA.castX ((partialRel A R I I).obj (fullSupport X))
        (show d + q + ((0 : ℕ) : ℤ) = d + q by simp) x) = x := by
    have key : ∀ {a b : ℤ} (e₁ : a = b) (e₂ : b = a)
        (y : ((partialRel A R I I).obj (fullSupport X)).X a),
        HA.castX ((partialRel A R I I).obj (fullSupport X)) e₂
          (HA.castX ((partialRel A R I I).obj (fullSupport X)) e₁ y) = y := by
      intro a b e₁ e₂ y
      subst e₁
      rfl
    exact key _ _ x
  refine Eq.trans ?_ H
  exact congrArg (fun z => ((VA.virtualPush A R h).f q).hom
    (HA.flagSumIn (relDiagram A R h (fullSupport X)) 0 (d + q)
      (HA.flagIn (relDiagram A R h (fullSupport X)) 0 (d + q + ((0 : ℕ) : ℤ))
        (HA.vertexFlag I) z))) e.symm

end Vertex

/-! ### Degreewise maps between regradings -/

theorem regradeShift_apply {C D : ChainComplex (ModuleCat.{0} R) ℕ} (g : ∀ i : ℕ, C.X i →ₗ[R] D.X i)
    (n n' m m' : ℤ) (e : n' - m' = n - m) (i : ℕ) (hi : n - (i : ℤ) = m)
    (hi' : n' - (i : ℤ) = m') (y : ((HA.regradeFunctor R n).obj C).X m) :
    regradeShift g n n' m m' e y =
      (D.extendXIso (ImplicitAtlas.chainIndex n') (i := i) (i' := m') hi').inv
        (g i ((C.extendXIso (ImplicitAtlas.chainIndex n) (i := i) (i' := m) hi).hom y)) := by
  obtain rfl : i = (n - m).toNat := by omega
  unfold regradeShift
  rw [dif_pos (show m ≤ n by omega)]
  rfl

/-! ### Pushforward between closed strata -/

section Stratum

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S]
  [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (h : GA.UnitsAt SA.atlas.lab R) {s t : S} (hst : s ≤ t)

theorem fixStratum_obstruction (I J : Finset ι) :
    fixStratum SA hv I J R (fullSupport X) hst ≫
        twistedObstruction (closedAtlas SA hv t) R I J =
      twistedObstruction (closedAtlas SA hv s) R I J := by
  unfold fixStratum twistedObstruction
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawStratum rawObstruction
  erw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun _ => rfl)

theorem partialPush_pushComp (I J : Finset ι) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q m m' : ℤ)
    (hm : m = SA.baseStrata.dim s + q) (hm' : m' = SA.baseStrata.dim t + q) (e : m' = m + k)
    (y : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA (fullSupport X) s)).X m) :
    ((VA.partialPush (closedAtlas SA hv t) R I J).f q).hom
        (HA.castX ((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA (fullSupport X) t)) hm'
          (pushComp SA hv R (fullSupport X) hst k hk I J m m' e y)) =
      ((VA.partialPush (closedAtlas SA hv s) R I J).f q).hom
        (HA.castX ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA (fullSupport X) s))
          hm y) := by
  subst hm hm'
  by_cases hq : q ≤ (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  swap
  · rw [partialPush_zero (closedAtlas SA hv t) R I J q (lt_of_not_ge hq),
      partialPush_zero (closedAtlas SA hv s) R I J q (lt_of_not_ge hq)]
    rfl
  rw [partialPush_component (closedAtlas SA hv t) R I J q hq,
    partialPush_component (closedAtlas SA hv s) R I J q hq]
  set i : ℕ := ((GA.dimE SA.atlas.lab Finset.univ : ℤ) - q).toNat with hi
  have h1 : SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (i : ℤ) =
      SA.baseStrata.dim s + q := by omega
  have h2 : SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ) - (i : ℤ) =
      SA.baseStrata.dim t + q := by omega
  have H := regradeShift_apply (R := R)
    (fun i => ((fixStratum SA hv I J R (fullSupport X) hst).f i).hom)
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + q) (SA.baseStrata.dim t + q) (by omega) i h1 h2 y
  have H' : HA.castX ((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA (fullSupport X) t))
      (rfl : SA.baseStrata.dim t + q = SA.baseStrata.dim t + q)
      (pushComp SA hv R (fullSupport X) hst k hk I J (SA.baseStrata.dim s + q)
        (SA.baseStrata.dim t + q) e y) = _ := H
  rw [H']
  have c := ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f i) (fixStratum_obstruction (R := R) SA hv hst I J))
  simp only [ModuleCat.comp_apply]
  have key : ∀ {M N : ModuleCat.{0} R} (e : M ≅ N) (z : N), e.hom.hom (e.inv.hom z) = z :=
    fun e z => e.inv_hom_id_apply z
  refine congrArg _ ?_
  refine (congrArg (fun z => ((twistedObstruction (closedAtlas SA hv t) R I J).f i).hom z)
    (key _ _)).trans ?_
  exact c _

/-- The pushforward of total complexes is compatible with (4.2.12). -/
theorem virtualPush_pushOp (k : ℤ) (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k)
    (q m m' : ℤ) (hm : m = SA.baseStrata.dim s + q) (hm' : m' = SA.baseStrata.dim t + q)
    (e : m' = m + k)
    (x : HA.flagSum (stratumDiagram SA hv R h (fullSupport X) s) m) :
    ((VA.virtualPush (closedAtlas SA hv t) R h).f q).hom
        (HA.castX ((virtualRel (closedAtlas SA hv t) R h).obj (closedK SA (fullSupport X) t)) hm'
          (pushOp SA hv R h (fullSupport X) hst k hk m m' e x)) =
      ((VA.virtualPush (closedAtlas SA hv s) R h).f q).hom
        (HA.castX ((virtualRel (closedAtlas SA hv s) R h).obj (closedK SA (fullSupport X) s))
          hm x) := by
  subst hm hm'
  refine LinearMap.congr_fun (f := ((VA.virtualPush (closedAtlas SA hv t) R h).f q).hom ∘ₗ
    pushOp SA hv R h (fullSupport X) hst k hk (SA.baseStrata.dim s + q)
      (SA.baseStrata.dim t + q) e)
    (g := ((VA.virtualPush (closedAtlas SA hv s) R h).f q).hom) (flagSum_ext _ _ _ _ ?_) x
  intro p σ y
  have H : pushOp SA hv R h (fullSupport X) hst k hk (SA.baseStrata.dim s + q)
      (SA.baseStrata.dim t + q) e
      (HA.flagSumIn (stratumDiagram SA hv R h (fullSupport X) s) p (SA.baseStrata.dim s + q)
        (HA.flagIn _ p _ σ y)) =
      HA.flagSumIn (stratumDiagram SA hv R h (fullSupport X) t) p (SA.baseStrata.dim t + q)
        (HA.flagIn _ p _ σ (pushComp SA hv R (fullSupport X) hst k hk (σ 0) (σ (Fin.last p))
          (SA.baseStrata.dim s + q + (p : ℤ)) (SA.baseStrata.dim t + q + (p : ℤ))
          (by omega) y)) :=
    flagShift_in _ _ k _ _ _ e p σ y
  refine (congrArg ((VA.virtualPush (closedAtlas SA hv t) R h).f q).hom H).trans ?_
  cases p with
  | succ p =>
    exact (virtualPush_positive (closedAtlas SA hv t) R h q p _).trans
      (virtualPush_positive (closedAtlas SA hv s) R h q p _).symm
  | zero =>
    obtain ⟨I, rfl⟩ : ∃ I, σ = HA.vertexFlag I := ⟨σ 0, eq_vertexFlag σ⟩
    refine (virtualPush_flag_vertex (closedAtlas SA hv t) h I q _).trans ?_
    refine Eq.trans ?_ (virtualPush_flag_vertex (closedAtlas SA hv s) h I q y).symm
    refine congrArg (fun z => transitionWeight SA.atlas.lab R h I ∅ • z) ?_
    exact partialPush_pushComp SA hv hst I I k hk q _ _ (by simp) (by simp) _ y

end Stratum

/-! ### The terms of the augmented complexes -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] (data : AugmentationData A R) (t : FlowTriple P)

theorem push_pushApp {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u) :
    AugmentedFlow.shiftMap (pushMap data t h h') (-t.vdim) ≫ pushApp data t h' =
      pushApp data t (h.trans h') := by
  by_cases e : s = s'
  · subst e
    have hp : pushMap data t h h' = 𝟙 _ := by
      unfold pushMap
      rw [dif_pos rfl]
      rfl
    rw [hp]
    erw [AugmentedFlow.shiftMap_id]
    exact Category.id_comp _
  have hp : pushMap data t h h' = pushHom data t h h' := by
    unfold pushMap
    rw [dif_neg e]
  rw [hp]
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have d₀ : (A.atlas t u).baseStrata.dim ⟨s, h.trans h'⟩ = t.vdim - (s.codim : ℤ) := by
    rw [A.baseStrata_eq]
    exact D.stratification_dim t s
  have d₁ : (A.atlas t u).baseStrata.dim ⟨s', h'⟩ = t.vdim - (s'.codim : ℤ) := by
    rw [A.baseStrata_eq]
    exact D.stratification_dim t s'
  exact virtualPush_pushOp (A.atlas t u) (data.valid t u) (data.units t u)
    (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) (codim_dim t h h') q
    (q - -t.vdim - (s.codim : ℤ)) (q - -t.vdim - (s'.codim : ℤ)) (by omega) (by omega)
    (by omega) x

end ImplicitAtlas.Full.FA.AugmentedCoherence
