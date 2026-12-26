import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Stalk
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Retract
import ImplicitAtlas.Impl.Full.VA.PartialPurity.ObsLine
import ImplicitAtlas.Impl.Full.VA.RelativePartial.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Proof
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConePres.Proof

/-!
Pardon, arXiv:1309.2370v6, Lemma 4.3.1: the partial virtual cochain complexes
`C^•_vir(X rel ∂)_{I,J}` and `C^•_vir(X)_{I,J}` are pure homotopy `K`-sheaves.

Both are natural retracts of the corresponding untwisted complexes (averaging over the
finite group, using that the obstruction line is free of rank one). The untwisted
complexes are pure: descent holds because they are chains of a support family, lower
vanishing because the deformation space is a manifold, and the stalks are computed in
`Stalk.lean`.
-/

open CategoryTheory TopologicalSpace Set
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι)

/-! ## The support family -/

theorem foot_unique {x : A.charts.space J} {y y' : A.charts.space ∅}
    (h : GA.Foot A.transitions ∅ J x y) (h' : GA.Foot A.transitions ∅ J x y') : y = y' := by
  obtain ⟨_, _, rfl⟩ := h
  obtain ⟨_, _, rfl⟩ := h'
  rfl

theorem isClosed_supp (K : KSet X) : IsClosed (VA.supp A I J K) := by
  have hF : IsClosed {x : A.charts.space J |
      ∃ x0 ∈ K.val, GA.Foot A.transitions ∅ J x (A.base x0)} := by
    have e : {x : A.charts.space J | ∃ x0 ∈ K.val, GA.Foot A.transitions ∅ J x (A.base x0)} =
        Subtype.val '' {w : GA.extraZero A.charts ∅ J |
          (A.transitions.psi ∅ J (Finset.empty_subset J) w).val ∈ A.base '' K.val} := by
      ext x
      constructor
      · rintro ⟨x0, hx0, _, z, e⟩
        exact ⟨⟨x, z⟩, ⟨x0, hx0, e.symm⟩, rfl⟩
      · rintro ⟨w, ⟨x0, hx0, e⟩, rfl⟩
        exact ⟨x0, hx0, Finset.empty_subset J, w.2, e.symm⟩
    rw [e]
    refine (GA.isClosed_extraZero (C := A.charts) ∅ J).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
    exact (K.2.image A.base.continuous).isClosed.preimage
      (continuous_subtype_val.comp (A.transitions.cont ∅ J (Finset.empty_subset J)))
  have e : VA.supp A I J K = (fun p : ↥(VA.deform A I J) => p.val.1) ⁻¹' {0} ∩
      (fun p : ↥(VA.deform A I J) => p.val.2.2) ⁻¹'
        {x : A.charts.space J | ∃ x0 ∈ K.val, GA.Foot A.transitions ∅ J x (A.base x0)} := rfl
  rw [e]
  exact (isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (hF.preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem supp_empty : VA.supp A I J ⟨∅, isCompact_empty⟩ = ∅ :=
  eq_empty_of_forall_not_mem fun _ ⟨_, _, hx, _⟩ => hx

theorem supp_union (B C U : KSet X) (h : U.1 = B.1 ∪ C.1) :
    VA.supp A I J U = VA.supp A I J B ∪ VA.supp A I J C := by
  ext p
  constructor
  · rintro ⟨h0, x, hx, hf⟩
    rw [h] at hx
    rcases hx with hx | hx
    · exact Or.inl ⟨h0, x, hx, hf⟩
    · exact Or.inr ⟨h0, x, hx, hf⟩
  · rintro (⟨h0, x, hx, hf⟩ | ⟨h0, x, hx, hf⟩)
    · exact ⟨h0, x, by rw [h]; exact Or.inl hx, hf⟩
    · exact ⟨h0, x, by rw [h]; exact Or.inr hx, hf⟩

theorem supp_inter (B C D : KSet X) (h : D.1 = B.1 ∩ C.1) :
    VA.supp A I J D = VA.supp A I J B ∩ VA.supp A I J C := by
  ext p
  constructor
  · rintro ⟨h0, x, hx, hf⟩
    rw [h] at hx
    exact ⟨⟨h0, x, hx.1, hf⟩, h0, x, hx.2, hf⟩
  · rintro ⟨⟨h0, x, hx, hf⟩, _, y, hy, hf'⟩
    obtain rfl : x = y := A.base.injective (foot_unique A J hf hf')
    exact ⟨h0, x, by rw [h]; exact ⟨hx, hy⟩, hf⟩

theorem supp_cont (K : KSet X) :
    VA.supp A I J K = ⋂₀ (VA.supp A I J '' {L : KSet X | K.1 ⊆ interior L.1}) := by
  apply Subset.antisymm
  · rintro p ⟨h0, x, hx, hf⟩ _ ⟨L, hL, rfl⟩
    exact ⟨h0, x, interior_subset (hL hx), hf⟩
  · intro p hp
    obtain ⟨L0, hL0, hKL0⟩ := exists_compact_superset K.2
    obtain ⟨h0, x, _, hf⟩ := hp _ ⟨⟨L0, hL0⟩, hKL0, rfl⟩
    refine ⟨h0, x, ?_, hf⟩
    by_contra hx
    obtain ⟨L, hL, hKL, hLx⟩ := exists_compact_between K.2 (isOpen_compl_singleton (x := x))
      (fun y hy (h : y = x) => hx (h ▸ hy))
    obtain ⟨_, y, hy, hf'⟩ := hp _ ⟨⟨L, hL⟩, hKL, rfl⟩
    obtain rfl : x = y := A.base.injective (foot_unique A J hf hf')
    exact hLx hy rfl

def famM : SupportFamily X ↥(VA.deform A I J) :=
  ⟨VA.supp A I J, fun _ _ h _ ⟨h0, x, hx, hf⟩ => ⟨h0, x, h hx, hf⟩⟩

def famN (N : Set ↥(VA.deform A I J)) : SupportFamily X ↥N :=
  ⟨fun K => Subtype.val ⁻¹' VA.supp A I J K, fun K L h =>
    preimage_mono ((famM A I J).mono K L h)⟩

variable (R : Type) [CommRing R]

theorem homK_M (m : ℤ) : homK (supportPairK R m (famM A I J)) :=
  supportPair_homK R m (famM A I J) (supp_empty A I J) (isClosed_supp A I J)
    (supp_union A I J) (supp_inter A I J) (supp_cont A I J)

theorem homK_N (m : ℤ) (N : Set ↥(VA.deform A I J)) :
    homK (supportPairK R m (famN A I J N)) := by
  refine supportPair_homK R m (famN A I J N) ?_ ?_ ?_ ?_ ?_
  · show Subtype.val ⁻¹' VA.supp A I J ⟨∅, isCompact_empty⟩ = ∅
    rw [supp_empty, preimage_empty]
  · exact fun K => (isClosed_supp A I J K).preimage continuous_subtype_val
  · intro B C U h
    show Subtype.val ⁻¹' VA.supp A I J U =
      Subtype.val ⁻¹' VA.supp A I J B ∪ Subtype.val ⁻¹' VA.supp A I J C
    rw [supp_union A I J B C U h, preimage_union]
  · intro B C D h
    show Subtype.val ⁻¹' VA.supp A I J D =
      Subtype.val ⁻¹' VA.supp A I J B ∩ Subtype.val ⁻¹' VA.supp A I J C
    rw [supp_inter A I J B C D h, preimage_inter]
  · intro K
    ext p
    constructor
    · rintro hp _ ⟨L, hL, rfl⟩
      exact (famM A I J).mono L K (hL.trans interior_subset) hp
    · intro hp
      show p.val ∈ VA.supp A I J K
      rw [supp_cont A I J K]
      rintro _ ⟨L, hL, rfl⟩
      exact hp _ ⟨L, hL, rfl⟩

/-! ## The deformation space is charted -/

theorem charted_discrete (Y : Type) [TopologicalSpace Y] [DiscreteTopology Y] : Charted 1 Y := by
  intro y
  have : Unique ↥({y} : Set Y) := Set.uniqueSingleton y
  have : Unique ↥({0} : Set (EuclideanSpace ℝ (Fin 1))) := Set.uniqueSingleton _
  have : Unique ↥(univ : Set ↥({0} : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨⟨⟨default, trivial⟩⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨{y}, isOpen_discrete _, rfl, {0}, convex_singleton 0, univ, isOpen_univ,
    ⟨Homeomorph.homeomorphOfUnique _ _⟩⟩

theorem charted_deform (hIJ : I ⊆ J) : ∃ n : ℕ, NeZero n ∧
    LocallyCompactSpace ↥(VA.deform A I J) ∧ Charted n ↥(VA.deform A I J) ∧
      Charted n ↥(VA.boundaryPart A I J) := by
  rcases isEmpty_or_nonempty ↥(VA.deform A I J) with h | ⟨⟨p⟩⟩
  · have : DiscreteTopology ↥(VA.deform A I J) := inferInstance
    exact ⟨1, ⟨one_ne_zero⟩, inferInstance, fun y => h.elim y, fun y => h.elim y.val⟩
  have hm : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) := by
    obtain ⟨y, hy, _⟩ := VA.deform_posFoot A I J p
    have h1 := (A.regular_dimension _ y hy).1
    have h2 : GA.dimE A.lab (VA.positiveIndex p.val.2.1) ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm⟩
  rcases Nat.eq_zero_or_pos (m' + I.card) with h0 | h0
  · have hI : I = ∅ := Finset.card_eq_zero.1 (by omega)
    have hm0 : d + (GA.dimE A.lab Finset.univ : ℤ) = 0 := by omega
    obtain ⟨hdisc, hbd⟩ := slice_discrete A I J hIJ hm0
    have hmem : ∀ q : ↥(VA.deform A I J), q ∈ sliceOne A I J := fun q a ha => by
      rw [hI] at ha
      exact absurd ha (Finset.not_mem_empty a)
    have : DiscreteTopology ↥(VA.deform A I J) :=
      DiscreteTopology.of_continuous_injective (f := fun q => (⟨q, hmem q⟩ : Slice A I J))
        (continuous_id.subtype_mk _) (fun a b h => congrArg Subtype.val h)
    have hE : IsEmpty ↥(VA.boundaryPart A I J) := ⟨fun q => by
      have : (⟨q.val, hmem q.val⟩ : Slice A I J) ∈ sliceBd A I J := q.property
      rw [hbd] at this
      exact this⟩
    exact ⟨1, ⟨one_ne_zero⟩, inferInstance, charted_discrete _, fun y => hE.elim y⟩
  · have : NeZero (m' + I.card) := ⟨h0.ne'⟩
    obtain ⟨c, _, htame⟩ := ImplicitAtlas.Impl.Full.VA.DeformationCharts.proved X ι d A I J hIJ
      (m' + I.card) (by push_cast; omega)
    letI := c
    have : LocallyCompactSpace (EuclideanHalfSpace (m' + I.card)) := halfSpace_locallyCompact _
    exact ⟨m' + I.card, ⟨h0.ne'⟩, ChartedSpace.locallyCompactSpace
      (EuclideanHalfSpace (m' + I.card)) _, charted_manifold _ _, charted_tame _ _ _ htame⟩

/-! ## Purity of the untwisted complexes -/

theorem weakLower_of_lower {Y : Type} [TopologicalSpace Y] (F : KComplex R Y)
    (h : CompactCech.lowerVanishing F) : weakLower F := by
  obtain ⟨N, hN⟩ := h
  exact fun _ => ⟨univ, N - 1, isOpen_univ, mem_univ _, fun K _ i hi => hN K i (by omega)⟩

theorem ex_target_of_cone {V T : CochainComplex (ModuleCat.{0} R) ℤ} (u : V ⟶ T)
    (hV : ∀ i (x : V.X i), x = 0) (q : ℤ) (h : Ex (HA.cone u) q) : Ex T q := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by ring⟩
  refine Ex_of_succ _ r fun y hy => ?_
  have hz : (HA.cone u).d (r + 1) (r + 1 + 1) ((0, y) : V.X (r + 1 + 1) × T.X (r + 1)) = 0 := by
    refine (cone_d_apply u (r + 1) 0 y).trans (Prod.ext ?_ ?_)
    · show -(V.d (r + 1 + 1) (r + 1 + 1 + 1) 0) = 0
      rw [map_zero, neg_zero]
    · show u.f (r + 1 + 1) 0 + T.d (r + 1) (r + 1 + 1) y = 0
      rw [map_zero, zero_add, hy]
  obtain ⟨w, hw⟩ := ex_get h r (r + 1 + 1) rfl rfl _ hz
  obtain ⟨a, b⟩ := (w : V.X (r + 1) × T.X r)
  have hw' := (cone_d_apply u r a b).symm.trans hw
  have h2 : u.f (r + 1) a + T.d r (r + 1) b = y := congrArg Prod.snd hw'
  rw [hV _ a, map_zero, zero_add] at h2
  exact ⟨b, h2⟩

theorem pureK_M (hIJ : I ⊆ J) :
    pureK (supportPairK R (d + (GA.dimE A.lab Finset.univ : ℤ)) (famM A I J)) := by
  obtain ⟨n, hn, hlc, hch, _⟩ := charted_deform A I J hIJ
  refine ⟨homK_M A I J R _, fun x q hq => ?_, ?_⟩
  · refine subsingleton_of_ex q (ex_target_of_cone R
      ((regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
        (pairArrow R (∅ : Set ↥(VA.deform A I J)) (VA.supp A I J ⟨{x}, isCompact_singleton⟩)))
      (regrade_zero_of _ _ (fun k c => ?_)) q
      (stalk_ex (R := R) A I J hIJ x ∅ (Or.inr rfl) q hq))
    exact pair_zero_of_univ _ (fun y => (y.property : False).elim) k c
  · exact weakLower_of_lower R _ (supportPair_lower R _ (famM A I J) n hch (isClosed_supp A I J))

def bdArrow (m : ℤ) (N : Set ↥(VA.deform A I J)) :
    KArrow (supportPairK R m (famN A I J N)) (supportPairK R m (famM A I J)) where
  app K := (regradeFunctor R m).map (pairArrow R N (VA.supp A I J K))
  naturality K L h := by
    show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
      (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ((pairMap_comp R _ _ _ _ _ _ _).trans
      (Eq.trans ?_ (pairMap_comp R _ _ _ _ _ _ _).symm))
    rfl

theorem pureK_cone (hIJ : I ⊆ J) :
    pureK (kCone (bdArrow A I J R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (VA.boundaryPart A I J))) := by
  obtain ⟨n, hn, hlc, hch, hchb⟩ := charted_deform A I J hIJ
  have hbc : IsClosed (VA.boundaryPart A I J) := (A.charts.bd_closed J).preimage
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have : LocallyCompactSpace ↥(VA.boundaryPart A I J) := hbc.locallyCompactSpace
  refine ⟨?_, fun x q hq => ?_, ?_⟩
  · exact (ImplicitAtlas.Full.XP.descent_proved (R := R) (X := X)).2.1 _
      (homK_N A I J R _ _) (homK_M A I J R _)
  · exact subsingleton_of_ex q (stalk_ex (R := R) A I J hIJ x _ (Or.inl rfl) q hq)
  · exact weakLower_of_lower R _ (ImplicitAtlas.Full.XP.ConePres.lowerVanishing_kCone _
      (supportPair_lower R _ (famN A I J _) n hchb
        (fun K => (isClosed_supp A I J K).preimage continuous_subtype_val))
      (supportPair_lower R _ (famM A I J) n hch (isClosed_supp A I J)))

/-! ## The twisted complexes are retracts -/

theorem unit_card (hU : GA.UnitsAt A.lab R) :
    IsUnit (Fintype.card (GA.Gamma A.lab Finset.univ) : R) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  exact IsUnit.prod_iff.2 (fun a _ => hU a.val)

theorem purity (hU : GA.UnitsAt A.lab R) (hIJ : I ⊆ J) :
    pureK (VA.partialRel A R I J) ∧ pureK (VA.partialAbs A R I J) := by
  obtain ⟨e⟩ := obsLine_free A.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A R hU
  let m : ℤ := d + (GA.dimE A.lab Finset.univ : ℤ)
  have hmul : ∀ (K : KSet X) (g h : GA.Gamma A.lab Finset.univ),
      VA.deformChainAct A R I J K (g * h) =
        VA.deformChainAct A R I J K h ≫ VA.deformChainAct A R I J K g :=
    fun K g h => VA.deformChainAct_mul A R I J K g h
  have hmulb : ∀ (K : KSet X) (g h : GA.Gamma A.lab Finset.univ),
      VA.boundaryChainAct A R I J K (g * h) =
        VA.boundaryChainAct A R I J K h ≫ VA.boundaryChainAct A R I J K g :=
    fun K g h => VA.boundaryChainAct_mul A R I J K g h
  let h2 : KRetract (VA.partialRel A R I J) (supportPairK R m (famM A I J)) :=
    { i :=
        { app := fun K => (regradeFunctor R m).map (fixedIncl R A.lab Finset.univ _
            (VA.deformChainAct A R I J K) θ)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedIncl_naturality R A.lab Finset.univ _
              (VA.deformChainAct A R I J K) _ (VA.deformChainAct A R I J L)
              (VA.rawRestrict A R I J K L h) θ (VA.rawRestrict_equivariant A R I J K L h)) }
      r :=
        { app := fun K => (regradeFunctor R m).map (fixedAvg R A.lab Finset.univ _
            (VA.deformChainAct A R I J K) θ (hmul K) hu)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedAvg_naturality R A.lab Finset.univ _
              (VA.deformChainAct A R I J K) _ (VA.deformChainAct A R I J L)
              (VA.rawRestrict A R I J K L h) θ (hmul K) hu
              (VA.rawRestrict_equivariant A R I J K L h) (hmul L)).symm }
      ri := fun K =>
        ((regradeFunctor R m).map_comp _ _).symm.trans ((congrArg (regradeFunctor R m).map
          (fixedIncl_avg R A.lab Finset.univ _ (VA.deformChainAct A R I J K) θ (hmul K) hu)).trans
            ((regradeFunctor R m).map_id _)) }
  let h1 : KRetract (VA.boundaryK A R I J)
      (supportPairK R m (famN A I J (VA.boundaryPart A I J))) :=
    { i :=
        { app := fun K => (regradeFunctor R m).map (fixedIncl R A.lab Finset.univ _
            (VA.boundaryChainAct A R I J K) θ)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedIncl_naturality R A.lab Finset.univ _
              (VA.boundaryChainAct A R I J K) _ (VA.boundaryChainAct A R I J L)
              (VA.boundaryRawRestrict A R I J K L h) θ
              (VA.boundaryRawRestrict_equivariant A R I J K L h)) }
      r :=
        { app := fun K => (regradeFunctor R m).map (fixedAvg R A.lab Finset.univ _
            (VA.boundaryChainAct A R I J K) θ (hmulb K) hu)
          naturality := fun K L h => by
            show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
              (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
            rw [← Functor.map_comp, ← Functor.map_comp]
            exact congrArg _ (fixedAvg_naturality R A.lab Finset.univ _
              (VA.boundaryChainAct A R I J K) _ (VA.boundaryChainAct A R I J L)
              (VA.boundaryRawRestrict A R I J K L h) θ (hmulb K) hu
              (VA.boundaryRawRestrict_equivariant A R I J K L h) (hmulb L)).symm }
      ri := fun K =>
        ((regradeFunctor R m).map_comp _ _).symm.trans ((congrArg (regradeFunctor R m).map
          (fixedIncl_avg R A.lab Finset.univ _ (VA.boundaryChainAct A R I J K) θ (hmulb K) hu)).trans
            ((regradeFunctor R m).map_id _)) }
  have hi : ∀ K, h1.i.app K ≫ (bdArrow A I J R m (VA.boundaryPart A I J)).app K =
      (VA.boundaryArrow A R I J).app K ≫ h2.i.app K := fun K => by
    show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
      (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (fixedIncl_naturality R A.lab Finset.univ _
      (VA.boundaryChainAct A R I J K) _ (VA.deformChainAct A R I J K)
      (VA.rawBoundaryIncl A R I J K) θ (VA.rawBoundaryIncl_equivariant A R I J K)).symm
  have hr : ∀ K, h1.r.app K ≫ (VA.boundaryArrow A R I J).app K =
      (bdArrow A I J R m (VA.boundaryPart A I J)).app K ≫ h2.r.app K := fun K => by
    show (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _ =
      (regradeFunctor R m).map _ ≫ (regradeFunctor R m).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (fixedAvg_naturality R A.lab Finset.univ _
      (VA.boundaryChainAct A R I J K) _ (VA.deformChainAct A R I J K)
      (VA.rawBoundaryIncl A R I J K) θ (hmulb K) hu
      (VA.rawBoundaryIncl_equivariant A R I J K) (hmul K))
  exact ⟨h2.pureK (pureK_M A I J R hIJ),
    (KRetract.cone (VA.boundaryArrow A R I J) (bdArrow A I J R m (VA.boundaryPart A I J))
      h1 h2 hi hr).pureK (pureK_cone A I J R hIJ)⟩

end ImplicitAtlas.Full.VA.PartialPurity

namespace ImplicitAtlas.Impl.Full.VA.PartialPurity

open ImplicitAtlas.Full

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R],
      ImplicitAtlas.Full.VA.PartialPurityStatement A R := by
  intro X _ _ _ ι _ _ d A R _ hU _ I J hIJ
  exact ImplicitAtlas.Full.VA.PartialPurity.purity A I J R hU hIJ

end ImplicitAtlas.Impl.Full.VA.PartialPurity
