import ImplicitAtlas.Specs.Full.XP.Completion.PureComparisonParts
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Proof

/-!
# Lemma 4.3.1, first assertion: partial virtual cochains are homotopy K-sheaves

Pardon, arXiv:1309.2370.  The partial virtual cochains over a compact set `K ⊆ X` are the
relative chains of the deformation space `Y` modulo the complement of the support over `K`,
i.e. the value of the supported singular chain system `S ↦ C_{m-•}(Y, Y ∖ S)` (Lemma A.6.3)
at the closed set `S = supp K`.  The map `K ↦ supp K` preserves the empty set, finite unions,
finite intersections and filtered intersections of compact neighbourhoods.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.XP.PureComparisonParts

/-! ### Facts about a supported system on closed sets -/

section Sets

variable {Y : Type} [TopologicalSpace Y] (m : ℤ)

theorem res_res (F : SetComplex ℚ Y) (S T U : Set Y) (h : T ⊆ S) (g : U ⊆ T) (n : ℤ)
    (x : (F.obj S).X n) :
    (F.res T U g).f n ((F.res S T h).f n x) = (F.res S U (g.trans h)).f n x := by
  rw [← F.res_comp S T U h g]
  rfl

theorem empty_vanishes (S : Set Y) (hS : S = ∅) (i : ℤ)
    (z : ((supportSet ℚ m Y).obj S).X i)
    (hz : ((supportSet ℚ m Y).obj S).d i (i + 1) z = 0) :
    ∃ y : ((supportSet ℚ m Y).obj S).X (i - 1),
      ((supportSet ℚ m Y).obj S).d (i - 1) i y = z := by
  subst hS
  exact (ImplicitAtlas.Full.XP.chain_axioms_proved ℚ m Y).1 i z hz

theorem mv_of_sets (SA SB SU SI : Set Y) (hA : IsClosed SA) (hB : IsClosed SB)
    (hU : SU = SA ∪ SB) (hI : SI = SA ∩ SB) (ha : SA ⊆ SU) (hb : SB ⊆ SU) (ia : SI ⊆ SA)
    (ib : SI ⊆ SB) (n : ℤ) (z : ((supportSet ℚ m Y).obj SU).X n)
    (a : ((supportSet ℚ m Y).obj SA).X (n - 1)) (b : ((supportSet ℚ m Y).obj SB).X (n - 1))
    (t : ((supportSet ℚ m Y).obj SI).X (n - 2))
    (hz : ((supportSet ℚ m Y).obj SU).d n (n + 1) z = 0)
    (hza : ((supportSet ℚ m Y).res SU SA ha).f n z = ((supportSet ℚ m Y).obj SA).d (n - 1) n a)
    (hzb : ((supportSet ℚ m Y).res SU SB hb).f n z = ((supportSet ℚ m Y).obj SB).d (n - 1) n b)
    (ht : ((supportSet ℚ m Y).res SA SI ia).f (n - 1) a -
      ((supportSet ℚ m Y).res SB SI ib).f (n - 1) b +
      ((supportSet ℚ m Y).obj SI).d (n - 2) (n - 1) t = 0) :
    ∃ (y : ((supportSet ℚ m Y).obj SU).X (n - 1)) (u : ((supportSet ℚ m Y).obj SA).X (n - 2))
      (v : ((supportSet ℚ m Y).obj SB).X (n - 2)) (w : ((supportSet ℚ m Y).obj SI).X (n - 3)),
      ((supportSet ℚ m Y).obj SU).d (n - 1) n y = z ∧
      ((supportSet ℚ m Y).res SU SA ha).f (n - 1) y -
        ((supportSet ℚ m Y).obj SA).d (n - 2) (n - 1) u = a ∧
      ((supportSet ℚ m Y).res SU SB hb).f (n - 1) y -
        ((supportSet ℚ m Y).obj SB).d (n - 2) (n - 1) v = b ∧
      ((supportSet ℚ m Y).res SA SI ia).f (n - 2) u -
        ((supportSet ℚ m Y).res SB SI ib).f (n - 2) v +
        ((supportSet ℚ m Y).obj SI).d (n - 3) (n - 2) w = t := by
  subst hU hI
  exact (ImplicitAtlas.Full.XP.chain_axioms_proved ℚ m Y).2.1 SA SB hA hB n z a b t hz hza hzb ht

end Sets

/-! ### The deformation support -/

section Support

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I J : Finset ι)

/-- The points of the deformation space with vanishing obstruction vector. -/
def zeroPart : Set ↥(deformation A I J) := {p | p.val.1 = 0}

theorem isClosed_zeroPart : IsClosed (zeroPart A I J) :=
  isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const

theorem mem_extraZero_of (p : zeroPart A I J) : p.1.val.2.2 ∈ extraZero A.charts ∅ J := by
  intro a _
  have h : p.1.val.1 = 0 := p.2
  rw [p.1.property.2.2.2.2.1 a, h, Pi.zero_apply, smul_zero]

/-- The base point below a point with vanishing obstruction vector. -/
def basePoint (p : zeroPart A I J) : X :=
  A.base.symm (A.transitions.psi ∅ J (Finset.empty_subset J)
    ⟨p.1.val.2.2, mem_extraZero_of A I J p⟩).val

theorem continuous_basePoint : Continuous (basePoint A I J) := by
  refine A.base.symm.continuous.comp (continuous_subtype_val.comp
    ((A.transitions.psi ∅ J (Finset.empty_subset J)).continuous.comp ?_))
  refine Continuous.subtype_mk ?_ _
  exact continuous_snd.comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

theorem foot_iff (p : zeroPart A I J) (x : X) :
    Foot A.charts A.transitions ∅ J p.1.val.2.2 (A.base x) ↔ basePoint A I J p = x := by
  unfold basePoint
  rw [show (A.base.symm (A.transitions.psi ∅ J (Finset.empty_subset J)
      ⟨p.1.val.2.2, mem_extraZero_of A I J p⟩).val = x) =
    ((A.transitions.psi ∅ J (Finset.empty_subset J)
      ⟨p.1.val.2.2, mem_extraZero_of A I J p⟩).val = A.base x) from
    propext A.base.toEquiv.symm_apply_eq]
  constructor
  · rintro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨Finset.empty_subset J, mem_extraZero_of A I J p, h⟩

theorem mem_support_iff (K : KSet X) (p : ↥(deformation A I J)) :
    p ∈ deformationSupport A I J K ↔
      ∃ hp : p ∈ zeroPart A I J, basePoint A I J ⟨p, hp⟩ ∈ K.1 := by
  constructor
  · rintro ⟨hp, x, hx, hf⟩
    refine ⟨hp, ?_⟩
    rw [(foot_iff A I J ⟨p, hp⟩ x).1 hf]
    exact hx
  · rintro ⟨hp, hx⟩
    exact ⟨hp, _, hx, (foot_iff A I J ⟨p, hp⟩ _).2 rfl⟩

theorem isClosed_support (K : KSet X) : IsClosed (deformationSupport A I J K) := by
  have h : deformationSupport A I J K = Subtype.val '' (basePoint A I J ⁻¹' K.1) := by
    ext p
    rw [mem_support_iff]
    constructor
    · rintro ⟨hp, hx⟩
      exact ⟨⟨p, hp⟩, hx, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
  rw [h]
  exact (isClosed_zeroPart A I J).isClosedMap_subtype_val _
    (K.2.isClosed.preimage (continuous_basePoint A I J))

theorem support_empty : deformationSupport A I J ⟨∅, isCompact_empty⟩ = ∅ := by
  refine Set.eq_empty_of_forall_not_mem fun p hp => ?_
  obtain ⟨_, h⟩ := (mem_support_iff A I J _ p).1 hp
  exact h

theorem support_union (K L U : KSet X) (h : U.1 = K.1 ∪ L.1) :
    deformationSupport A I J U = deformationSupport A I J K ∪ deformationSupport A I J L := by
  ext p
  rw [Set.mem_union, mem_support_iff, mem_support_iff, mem_support_iff, h]
  constructor
  · rintro ⟨hp, hx | hx⟩
    exacts [Or.inl ⟨hp, hx⟩, Or.inr ⟨hp, hx⟩]
  · rintro (⟨hp, hx⟩ | ⟨hp, hx⟩)
    exacts [⟨hp, Or.inl hx⟩, ⟨hp, Or.inr hx⟩]

theorem support_inter (K L N : KSet X) (h : N.1 = K.1 ∩ L.1) :
    deformationSupport A I J N = deformationSupport A I J K ∩ deformationSupport A I J L := by
  ext p
  rw [Set.mem_inter_iff, mem_support_iff, mem_support_iff, mem_support_iff, h]
  constructor
  · rintro ⟨hp, hK, hL⟩
    exact ⟨⟨hp, hK⟩, ⟨hp, hL⟩⟩
  · rintro ⟨⟨hp, hK⟩, ⟨_, hL⟩⟩
    exact ⟨hp, hK, hL⟩

/-- The supports of the compact neighbourhoods of `K`. -/
def nbhdSupports (K : KSet X) : Set (Set ↥(deformation A I J)) :=
  {T | ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ T = deformationSupport A I J L}

/-- The intersection of two compact sets. -/
def interK (L M : KSet X) : KSet X := ⟨L.1 ∩ M.1, L.2.inter_right M.2.isClosed⟩

theorem subset_interior_interK {K L M : KSet X} (hL : K.1 ⊆ interior L.1)
    (hM : K.1 ⊆ interior M.1) : K.1 ⊆ interior (interK L M).1 := by
  show K.1 ⊆ interior (L.1 ∩ M.1)
  rw [interior_inter]
  exact Set.subset_inter hL hM

theorem support_interK (L M : KSet X) : deformationSupport A I J (interK L M) =
    deformationSupport A I J L ∩ deformationSupport A I J M :=
  support_inter A I J L M _ rfl

theorem univ_nbhd (K : KSet X) : K.1 ⊆ interior (⟨Set.univ, isCompact_univ⟩ : KSet X).1 := by
  show K.1 ⊆ interior Set.univ
  rw [interior_univ]
  exact Set.subset_univ _

theorem filtered_nbhdSupports (K : KSet X) : FilteredClosedFamily (nbhdSupports A I J K) := by
  refine ⟨⟨_, ⟨Set.univ, isCompact_univ⟩, univ_nbhd K, rfl⟩, ?_, ?_⟩
  · rintro T ⟨L, _, rfl⟩
    exact isClosed_support A I J L
  · rintro T ⟨L, hL, rfl⟩ T' ⟨M, hM, rfl⟩
    refine ⟨_, ⟨interK L M, subset_interior_interK hL hM, rfl⟩, ?_, ?_⟩
    · rw [support_interK]
      exact Set.inter_subset_left
    · rw [support_interK]
      exact Set.inter_subset_right

theorem support_eq_sInter (K : KSet X) :
    deformationSupport A I J K = ⋂₀ nbhdSupports A I J K := by
  apply Set.Subset.antisymm
  · refine Set.subset_sInter ?_
    rintro T ⟨L, hL, rfl⟩
    exact deformationSupport_mono A I J L K (hL.trans interior_subset)
  · intro p hp
    have huniv := Set.mem_sInter.1 hp _
      ⟨⟨Set.univ, isCompact_univ⟩, univ_nbhd K, rfl⟩
    obtain ⟨hz, _⟩ := (mem_support_iff A I J _ p).1 huniv
    refine (mem_support_iff A I J K p).2 ⟨hz, ?_⟩
    by_contra hx
    obtain ⟨V, hVo, hKV, hVx⟩ := normal_exists_closure_subset K.2.isClosed
      (isOpen_compl_singleton (x := basePoint A I J ⟨p, hz⟩))
      (fun y hy h => hx (by rw [Set.mem_singleton_iff] at h; rwa [h] at hy))
    have hmem := Set.mem_sInter.1 hp _
      ⟨⟨closure V, isClosed_closure.isCompact⟩,
        hKV.trans (hVo.subset_interior_iff.2 subset_closure), rfl⟩
    obtain ⟨_, h⟩ := (mem_support_iff A I J _ p).1 hmem
    exact hVx h rfl

end Support

/-! ### The theorem -/

theorem proved : ImplicitAtlas.Full.XP.PureComparisonParts.PartialSheafStatement := by
  intro X _ _ _ ι _ _ d A I J _
  refine ⟨fun i => ?_, ?_, ?_⟩
  · intro z hz
    exact empty_vanishes (d + ∑ a : ι, (A.charts.dim a : ℤ)) _ (support_empty A I J) i z hz
  · intro KA KB KU KI hU hI ha hb ia ib n z a b t hz hza hzb ht
    exact mv_of_sets (d + ∑ a : ι, (A.charts.dim a : ℤ))
      (deformationSupport A I J KA) (deformationSupport A I J KB)
      (deformationSupport A I J KU) (deformationSupport A I J KI)
      (isClosed_support A I J KA) (isClosed_support A I J KB)
      (support_union A I J KA KB KU hU) (support_inter A I J KA KB KI hI)
      (deformationSupport_mono A I J KU KA ha) (deformationSupport_mono A I J KU KB hb)
      (deformationSupport_mono A I J KA KI ia) (deformationSupport_mono A I J KB KI ib)
      n z a b t hz hza hzb ht
  · intro K i
    obtain ⟨F, hF⟩ : ∃ F : SetComplex ℚ ↥(deformation A I J),
        F = supportSet ℚ (d + ∑ a : ι, (A.charts.dim a : ℤ)) ↥(deformation A I J) := ⟨_, rfl⟩
    have hobj : ∀ L : KSet X, (partialVirtual A I J).obj L = F.obj (deformationSupport A I J L) :=
      fun L => by rw [hF]; rfl
    have hcomp : ∀ n, F.chainComparison (deformationSupport A I J K) (nbhdSupports A I J K) n := by
      intro n
      rw [hF]
      exact support_chainComparison ℚ _ _ _ _ (support_eq_sInter A I J K)
        (filtered_nbhdSupports A I J K) n
    have hsub : ∀ (L M : KSet X), M.1 ⊆ L.1 →
        deformationSupport A I J M ⊆ deformationSupport A I J L :=
      fun L M h => deformationSupport_mono A I J L M h
    have hKsub : ∀ L : KSet X, K.1 ⊆ interior L.1 → K.1 ⊆ L.1 :=
      fun L h => h.trans interior_subset
    -- the two parts of the chain comparison, in terms of compact neighbourhoods
    have ext1 : ∀ (n : ℤ) (z : (F.obj (deformationSupport A I J K)).X n),
        ∃ (L : KSet X) (hL : K.1 ⊆ interior L.1)
          (b : (F.obj (deformationSupport A I J L)).X n),
          (F.res _ _ (hsub L K (hKsub L hL))).f n b = z := by
      intro n z
      obtain ⟨T, ⟨L, hL, rfl⟩, _, b, hb⟩ := (hcomp n).1 z
      exact ⟨L, hL, b, hb⟩
    have ext2 : ∀ (n : ℤ) (L : KSet X) (hL : K.1 ⊆ interior L.1)
        (b : (F.obj (deformationSupport A I J L)).X n),
        (F.res _ _ (hsub L K (hKsub L hL))).f n b = 0 →
        ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1),
          (F.res _ _ (hsub L M g)).f n b = 0 := by
      intro n L hL b hb
      obtain ⟨T, ⟨M, hM, rfl⟩, g, hg⟩ := (hcomp n).2 _ ⟨L, hL, rfl⟩
        (hsub L K (hKsub L hL)) b hb
      refine ⟨interK M L, subset_interior_interK hM hL, Set.inter_subset_right, ?_⟩
      have h1 : deformationSupport A I J (interK M L) ⊆ deformationSupport A I J M :=
        hsub M (interK M L) Set.inter_subset_left
      have h2 := res_res F _ _ _ g h1 n b
      rw [hg, map_zero] at h2
      exact h2.symm
    have key1 : ∀ (z : (F.obj (deformationSupport A I J K)).X i),
        (F.obj (deformationSupport A I J K)).d i (i + 1) z = 0 →
        ∃ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
          (a : (F.obj (deformationSupport A I J L)).X i)
          (y : (F.obj (deformationSupport A I J K)).X (i - 1)),
          (F.obj (deformationSupport A I J L)).d i (i + 1) a = 0 ∧
          (F.res _ _ (hsub L K h)).f i a - z =
            (F.obj (deformationSupport A I J K)).d (i - 1) i y := by
      intro z hz
      obtain ⟨L, hL, b, hb⟩ := ext1 i z
      have h0 : (F.res _ _ (hsub L K (hKsub L hL))).f (i + 1)
          ((F.obj (deformationSupport A I J L)).d i (i + 1) b) = 0 := by
        rw [← cochainHom_comm, hb, hz]
      obtain ⟨M, hM, g, hg⟩ := ext2 (i + 1) L hL _ h0
      refine ⟨M, hM, hKsub M hM, (F.res _ _ (hsub L M g)).f i b, 0, ?_, ?_⟩
      · rw [cochainHom_comm, hg]
      · rw [res_res, map_zero, sub_eq_zero]
        exact hb
    have key2 : ∀ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
        (a : (F.obj (deformationSupport A I J L)).X i),
        (F.obj (deformationSupport A I J L)).d i (i + 1) a = 0 →
        (∃ y : (F.obj (deformationSupport A I J K)).X (i - 1),
          (F.obj (deformationSupport A I J K)).d (i - 1) i y = (F.res _ _ (hsub L K h)).f i a) →
        ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1)
          (b : (F.obj (deformationSupport A I J M)).X (i - 1)),
          (F.obj (deformationSupport A I J M)).d (i - 1) i b = (F.res _ _ (hsub L M g)).f i a := by
      rintro L hL h a _ ⟨y, hy⟩
      obtain ⟨L', hL', b, hb⟩ := ext1 (i - 1) y
      have hN := subset_interior_interK hL hL'
      have gL : (interK L L').1 ⊆ L.1 := Set.inter_subset_left
      have gL' : (interK L L').1 ⊆ L'.1 := Set.inter_subset_right
      obtain ⟨c, hc⟩ : ∃ c : (F.obj (deformationSupport A I J (interK L L'))).X i,
          c = (F.res _ _ (hsub L _ gL)).f i a -
            (F.obj (deformationSupport A I J (interK L L'))).d (i - 1) i
              ((F.res _ _ (hsub L' _ gL')).f (i - 1) b) := ⟨_, rfl⟩
      have hc0 : (F.res _ _ (hsub _ K (hKsub _ hN))).f i c = 0 := by
        rw [hc, map_sub, ← cochainHom_comm, res_res, res_res, hb, hy, sub_self]
      obtain ⟨M, hM, g, hg⟩ := ext2 i _ hN c hc0
      refine ⟨M, hM, g.trans gL, (F.res _ _ (hsub L' M (g.trans gL'))).f (i - 1) b, ?_⟩
      rw [hc, map_sub, ← cochainHom_comm, res_res, res_res, sub_eq_zero] at hg
      exact hg.symm
    subst hF
    exact ⟨key1, key2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf

end
