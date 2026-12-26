import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Lift
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Walk

/-! Singular chains on the slices of the closed strata representing a closed family of slice
cochains, and the relations between them near the point. -/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open scoped Classical
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
  (hv : ClosedStratumValid SA) (I : Finset ι) (R : Type) [CommRing R] (K : KSet X)

/-- The component of a slice cochain in chain degree `k`. -/
def liftS (s : S) (k : ℕ) (h : sdeg SA s - (k:ℤ) = 0) :
    (sliceC SA hv I R K s).X 0 →ₗ[R]
      (sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).X k :=
  ((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).extendXIso
    (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k) (i' := 0) h).hom.hom

/-- The relative chain of the slice obtained by evaluating the coefficient line at `ω`. -/
def etaS (ω : GA.ObsLine SA.atlas.lab Finset.univ R) (s : S) (k : ℕ)
    (h : sdeg SA s - (k:ℤ) = 0) :
    (sliceC SA hv I R K s).X 0 →ₗ[R]
      (HA.singularPair R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ).X k :=
  ((evalChains SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv s) R I
    (closedK SA K s)) ω).f k).hom.comp (liftS SA hv I R K s k h)

/-- A singular chain representing the evaluated cochain. -/
def zetaS (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) (k : ℕ) :
    singularChain R (slS SA hv I s) k :=
  if h : sdeg SA s - (k:ℤ) = 0 then
    Classical.choose (pr_surj (R := R)
      (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ k
      (etaS SA hv I R K ω s k h (w s)))
  else 0

theorem pr_zetaS (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) (k : ℕ) (h : sdeg SA s - (k:ℤ) = 0) :
    pr R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ k
      (zetaS SA hv I R K ω w s k) = etaS SA hv I R K ω s k h (w s) := by
  unfold zetaS
  rw [dif_pos h]
  exact Classical.choose_spec (pr_surj (R := R) _ k (etaS SA hv I R K ω s k h (w s)))

theorem zetaS_eq_zero (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) (k : ℕ) (h : sdeg SA s - (k:ℤ) ≠ 0) :
    zetaS SA hv I R K ω w s k = 0 := dif_neg h

/-- The coefficient used in the relations. -/
def coeffS (t s : S) : R := ((cc SA t s : ℤ) : R)

/-- The signed sum which should vanish near the point. -/
def relS (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (s : S) (k : ℕ) :
    singularChain R (slS SA hv I s) k :=
  (((singularFunctor R).obj (TopCat.of (slS SA hv I s))).d (k+1) k).hom
      (zetaS SA hv I R K ω w s (k+1)) +
    ∑ t : S, (if h : t ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim t + 1 then
      coeffS SA R t s • push R k (sliceIncl SA hv I h.1) (zetaS SA hv I R K ω w t k) else 0)

theorem extendXIso_inv_hom (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℤ) (i : ℕ) (i' : ℤ)
    (h : (ImplicitAtlas.chainIndex n).f i = i') (z : C.X i) :
    (C.extendXIso (ImplicitAtlas.chainIndex n) h).hom.hom
      ((C.extendXIso (ImplicitAtlas.chainIndex n) h).inv.hom z) = z :=
  ConcreteCategory.congr_hom (C.extendXIso (ImplicitAtlas.chainIndex n) h).inv_hom_id z

/-- The differential of a regraded slice complex in the lowest cochain degree. -/
theorem liftS_d (s : S) (k : ℕ) (h : sdeg SA s - ((k+1 : ℕ):ℤ) = 0)
    (h' : sdeg SA s - (k:ℤ) = 0 + 1) (x : (sliceC SA hv I R K s).X 0) :
    ((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).extendXIso
        (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k) (i' := 0+1) h').hom.hom
      ((sliceC SA hv I R K s).d 0 (0+1) x) =
    ((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).d (k+1) k).hom
      (liftS SA hv I R K s (k+1) h x) := by
  have e := HomologicalComplex.extend_d_eq
    (sliceChains (closedAtlas SA hv s) R I (closedK SA K s))
    (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k+1) (j := k) (i' := 0) (j' := 0+1) h h'
  have e' := ConcreteCategory.congr_hom e x
  have e'' : (sliceC SA hv I R K s).d 0 (0+1) x =
      ((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).extendXIso
        (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k) (i' := 0+1) h').inv.hom
        (((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).d (k+1) k).hom
          (liftS SA hv I R K s (k+1) h x)) := e'
  rw [e'', extendXIso_inv_hom]

/-- The pushforward of a slice cochain, read in chain degrees. -/
theorem liftS_push {t s : S} (hts : t ≤ s) (hk : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (k : ℕ) (ht : sdeg SA t - (k:ℤ) = 0) (h' : sdeg SA s - (k:ℤ) = 0 + 1)
    (x : (sliceC SA hv I R K t).X 0) :
    ((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).extendXIso
        (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k) (i' := 0+1) h').hom.hom
      (slicePush SA hv I R K hts 1 hk 0 (0+1) rfl x) =
    ((slPush SA hv I R K hts).f k).hom (liftS SA hv I R K t k ht x) := by
  have q : sdeg SA t - (k:ℤ) = 0 := ht
  have q' : sdeg SA s - (k:ℤ) = 0 + 1 := h'
  unfold slicePush liftS
  have hsub : ∀ (a b : ℤ) (ha : sdeg SA t - (k:ℤ) = a) (hb : sdeg SA s - (k:ℤ) = b)
      (hab : b = a + 1) (y : (sliceC SA hv I R K t).X a),
      ((sliceChains (closedAtlas SA hv s) R I (closedK SA K s)).extendXIso
          (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k) (i' := b) hb).hom.hom
        (regradeShift (fun i => ((slPush SA hv I R K hts).f i).hom) (sdeg SA t) (sdeg SA s) a b
          (by unfold sdeg at *; omega) y) =
      ((slPush SA hv I R K hts).f k).hom
        (((sliceChains (closedAtlas SA hv t) R I (closedK SA K t)).extendXIso
          (ImplicitAtlas.chainIndex (sdeg SA t)) (i := k) (i' := a) ha).hom.hom y) := by
    intro a b ha hb hab y
    subst ha hb
    rw [regradeShift_eq _ _ _ _ _ _ k rfl]
    exact extendXIso_inv_hom R _ _ _ _ _ _
  exact hsub 0 (0+1) q q' rfl x

/-- The relations of the cochain family become relations of relative chains. -/
theorem pr_relS (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0)
    (s : S) (k : ℕ) (hs : sdeg SA s = (k:ℤ) + 1) :
    pr R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ k
      (relS SA hv I R K ω w s k) = 0 := by
  have h1 : sdeg SA s - ((k+1 : ℕ):ℤ) = 0 := by push_cast; omega
  have h' : sdeg SA s - (k:ℤ) = 0 + 1 := by omega
  set A := (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ with hA
  set Cs := sliceChains (closedAtlas SA hv s) R I (closedK SA K s) with hCs
  set ev := evalChains SA.atlas.lab Finset.univ _
    (sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s)) ω with hev
  -- the argument of the evaluation is the relation of the family
  let Phi : (sliceC SA hv I R K s).X (0+1) →ₗ[R] (HA.singularPair R A).X k :=
    ((ev.f k).hom).comp ((Cs.extendXIso (ImplicitAtlas.chainIndex (sdeg SA s)) (i := k)
      (i' := 0+1) h').hom.hom)
  have rel0 : Phi ((sliceC SA hv I R K s).d 0 (0+1) (w s) +
      ∑ t, pC SA hv I R K t s 0 (0+1) rfl (w t)) = 0 := by
    rw [hw s, map_zero]
  have main : pr R A k (relS SA hv I R K ω w s k) =
      Phi ((sliceC SA hv I R K s).d 0 (0+1) (w s)) +
        ∑ t, Phi (pC SA hv I R K t s 0 (0+1) rfl (w t)) := by
    unfold relS
    rw [map_add, map_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t _ => ?_)
    · have c := ConcreteCategory.congr_hom
        ((HA.singularPairProj R A).comm (k+1) k) (zetaS SA hv I R K ω w s (k+1))
      simp only [ModuleCat.comp_apply] at c
      change ((HA.singularPairProj R A).f k).hom
        ((((singularFunctor R).obj (TopCat.of (slS SA hv I s))).d (k+1) k).hom
          (zetaS SA hv I R K ω w s (k+1))) = _
      refine c.symm.trans ?_
      change (HA.singularPair R A).d (k+1) k (pr R A (k+1) (zetaS SA hv I R K ω w s (k+1))) = _
      rw [pr_zetaS SA hv I R K ω w s (k+1) h1]
      have c2 := ConcreteCategory.congr_hom (ev.comm (k+1) k) (liftS SA hv I R K s (k+1) h1 (w s))
      simp only [ModuleCat.comp_apply] at c2
      refine c2.trans ?_
      change (ev.f k).hom ((Cs.d (k+1) k).hom (liftS SA hv I R K s (k+1) h1 (w s))) = _
      rw [← liftS_d SA hv I R K s k h1 h' (w s)]
      rfl
    · by_cases hc : t ≤ s ∧ SA.baseStrata.dim s = SA.baseStrata.dim t + 1
      · have ht : sdeg SA t - (k:ℤ) = 0 := by
          have := hc.2
          unfold sdeg at hs ⊢
          omega
        rw [dif_pos hc, map_smul]
        have p1 : (pr R A k) (push R k (sliceIncl SA hv I hc.1) (zetaS SA hv I R K ω w t k)) =
            ((rawSlicePush SA hv I R K hc.1).f k).hom
              (pr R (sliceSupport (closedAtlas SA hv t) I (closedK SA K t))ᶜ k
                (zetaS SA hv I R K ω w t k)) :=
          (congrArg (fun g : (singularFunctor R).obj (TopCat.of (slS SA hv I t)) ⟶
              HA.singularPair R A => g.f k (zetaS SA hv I R K ω w t k))
            (pairMap_proj R (sliceSupport (closedAtlas SA hv t) I (closedK SA K t))ᶜ A
              (sliceIncl SA hv I hc.1)
              (fun p (hp : p ∈ (sliceSupport (closedAtlas SA hv t) I (closedK SA K t))ᶜ) hq =>
                hp ((mem_sliceSupport_incl SA hv I K hc.1 p).1 hq)))).symm
        rw [p1, pr_zetaS SA hv I R K ω w t k ht]
        have p2 := ConcreteCategory.congr_hom (congrArg (fun g => g.f k)
          (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_fixedMap R
            SA.atlas.lab Finset.univ _ (sliceChainAct (closedAtlas SA hv t) R I (closedK SA K t))
            _ (sliceChainAct (closedAtlas SA hv s) R I (closedK SA K s))
            (rawSlicePush SA hv I R K hc.1) (rawSlicePush_equivariant SA hv I R K hc.1) ω))
          (liftS SA hv I R K t k ht (w t))
        unfold etaS
        rw [LinearMap.comp_apply]
        refine (congrArg (fun y => coeffS SA R t s • y) p2.symm).trans ?_
        have p3 : pC SA hv I R K t s 0 (0+1) rfl (w t) =
            coeffS SA R t s • slicePush SA hv I R K hc.1 1 hc.2 0 (0+1) rfl (w t) := by
          unfold pC coeffS
          rw [dif_pos hc]
          rfl
        rw [p3, map_smul]
        refine congrArg _ ?_
        change (ev.f k).hom (((slPush SA hv I R K hc.1).f k).hom (liftS SA hv I R K t k ht (w t))) =
          Phi (slicePush SA hv I R K hc.1 1 hc.2 0 (0+1) rfl (w t))
        rw [← liftS_push SA hv I R K hc.1 hc.2 k ht h' (w t)]
        rfl
      · rw [dif_neg hc, map_zero,
          show pC SA hv I R K t s 0 (0+1) rfl = 0 from dif_neg hc, LinearMap.zero_apply, map_zero]
  rw [main, ← map_sum, ← map_add]
  exact rel0

theorem relS_mem (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0)
    (s : S) (k : ℕ) :
    relS SA hv I R K ω w s k ∈
      supp R (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ k := by
  by_cases hs : sdeg SA s = (k:ℤ) + 1
  · exact (pr_eq_zero _ _ _).1 (pr_relS SA hv I R K ω w hw s k hs)
  · have z1 : zetaS SA hv I R K ω w s (k+1) = 0 :=
      zetaS_eq_zero SA hv I R K ω w s (k+1) (by push_cast; omega)
    have z2 : relS SA hv I R K ω w s k = 0 := by
      unfold relS
      rw [z1, map_zero, zero_add]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hc
      · have : zetaS SA hv I R K ω w t k = 0 := by
          refine zetaS_eq_zero SA hv I R K ω w t k fun ht => hs ?_
          have := hc.2
          unfold sdeg at ht ⊢
          omega
        rw [this, map_zero, smul_zero]
      · rfl
    rw [z2]
    exact Submodule.zero_mem _

theorem exists_relS_compact (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0) (s : S) :
    ∃ C : Set (slS SA hv I s), C ⊆ (sliceSupport (closedAtlas SA hv s) I (closedK SA K s))ᶜ ∧
      IsCompact C ∧
      ∀ k : ℕ, sdeg SA s = (k:ℤ) + 1 → relS SA hv I R K ω w s k ∈ supp R C k := by
  rcases Classical.em (∃ k : ℕ, sdeg SA s = (k:ℤ) + 1) with ⟨k, hk⟩ | hn
  · obtain ⟨C, hC, hCc, hm⟩ := compact_supp (relS_mem SA hv I R K ω w hw s k)
    refine ⟨C, hC, hCc, fun k' hk' => ?_⟩
    have e : k' = k := by omega
    rw [e]
    exact hm
  · exact ⟨∅, Set.empty_subset _, isCompact_empty, fun k hk => absurd ⟨k, hk⟩ hn⟩

scoped instance slTop_t2 : T2Space (SliceSpace SA.atlas I) := by
  have h1 : T2Space (SA.atlas.Regular I) :=
    inferInstanceAs (T2Space {p // p ∈ SA.atlas.charts.reg I})
  have h2 : T2Space (GA.E SA.atlas.lab (Finset.univ \ I)) := obs_t2 _ _
  exact @Prod.t2Space _ _ _ h1 _ h2

/-- There is an open neighbourhood of the support of the point in the whole slice on whose
preimages all the relations hold. -/
theorem exists_relS_nhd (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0)
    (hw : ∀ t, (sliceC SA hv I R K t).d 0 (0+1) (w t) +
      ∑ s, pC SA hv I R K s t 0 (0+1) rfl (w s) = 0) :
    ∃ N : Set (SliceSpace SA.atlas I), IsOpen N ∧ sliceSupport SA.atlas I K ⊆ N ∧
      ∀ s k, relS SA hv I R K ω w s k ∈ supp R (sliceInclTop SA hv I s ⁻¹' N)ᶜ k := by
  have pick := exists_relS_compact SA hv I R K ω w hw
  choose C hC hCc hm using pick
  let N : Set (SliceSpace SA.atlas I) := (⋃ s, sliceInclTop SA hv I s '' C s)ᶜ
  refine ⟨N, ?_, ?_, fun s k => ?_⟩
  · exact (isCompact_iUnion fun s => (hCc s).image
      (sliceInclTop SA hv I s).continuous).isClosed.isOpen_compl
  · intro p hp hm'
    obtain ⟨s, q, hq, rfl⟩ := Set.mem_iUnion.1 hm'
    exact hC s hq ((mem_sliceSupport_inclTop SA hv I K s q).2 hp)
  · by_cases hs : sdeg SA s = (k:ℤ) + 1
    · have hsub : C s ⊆ (sliceInclTop SA hv I s ⁻¹' N)ᶜ := by
        intro p hp hq
        exact hq (Set.mem_iUnion.2 ⟨s, p, hp, rfl⟩)
      exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono hsub k (hm s k hs)
    · have z2 : relS SA hv I R K ω w s k = 0 := by
        have z1 : zetaS SA hv I R K ω w s (k+1) = 0 :=
          zetaS_eq_zero SA hv I R K ω w s (k+1) (by push_cast; omega)
        unfold relS
        rw [z1, map_zero, zero_add]
        refine Finset.sum_eq_zero fun t _ => ?_
        split_ifs with hc
        · have : zetaS SA hv I R K ω w t k = 0 := by
            refine zetaS_eq_zero SA hv I R K ω w t k fun ht => hs ?_
            have := hc.2
            unfold sdeg at ht ⊢
            omega
          rw [this, map_zero, smul_zero]
        · rfl
      rw [z2]
      exact Submodule.zero_mem _

/-- The cycle data of a closed family on a small enough open set. -/
def cycleData (ω : GA.ObsLine SA.atlas.lab Finset.univ R)
    (w : ∀ s, (sliceC SA hv I R K s).X 0) (N : Set (SliceSpace SA.atlas I))
    (hN : ∀ s k, relS SA hv I R K ω w s k ∈ supp R (sliceInclTop SA hv I s ⁻¹' N)ᶜ k) :
    CycleData SA hv I R N where
  chain s k := zetaS SA hv I R K ω w s k
  coeff := coeffS SA R
  coeff_unit t s hts hd := (cc_isUnit SA hts hd).map (Int.castRingHom R)
  rel s k := hN s k

/-- Shrinking the open set of the cycle data. -/
def CycleData.restrict {SA₁ : StratifiedAtlas X S ι d} {hv₁ : ClosedStratumValid SA₁}
    {I₁ : Finset ι} {R₁ : Type} [CommRing R₁] {N N' : Set (SliceSpace SA₁.atlas I₁)}
    (c : CycleData SA₁ hv₁ I₁ R₁ N) (h : N' ⊆ N) : CycleData SA₁ hv₁ I₁ R₁ N' where
  chain := c.chain
  coeff := c.coeff
  coeff_unit := c.coeff_unit
  rel s k := ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono (Set.compl_subset_compl.2 (Set.preimage_mono h)) k (c.rel s k)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
