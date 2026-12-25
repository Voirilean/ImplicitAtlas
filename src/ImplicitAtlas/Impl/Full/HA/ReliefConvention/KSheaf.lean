import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf.Manifold
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.ConePres.Proof

/-!
# Pardon A.6.4 · `F•` is a pure homotopy `K`-sheaf
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.XP.ReliefStalks
open scoped Topology

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

variable (R : Type) [CommRing R]

theorem d_comm {A B : ComplexOf R} (f : A ⟶ B) (i j : ℤ) (x : A.X i) :
    B.d i j (f.f i x) = f.f j (A.d i j x) :=
  congrArg (fun g : A.X i ⟶ B.X j => g x) (f.comm i j)

variable {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P]

theorem setRes_res (m : ℤ) {S T U : Set P} (h : T ⊆ S) (g : U ⊆ T) (n : ℤ)
    (x : ((supportSet R m P).obj S).X n) :
    ((supportSet R m P).res T U g).f n (((supportSet R m P).res S T h).f n x) =
      ((supportSet R m P).res S U (g.trans h)).f n x :=
  congrArg (fun f : (supportSet R m P).obj S ⟶ (supportSet R m P).obj U => f.f n x)
    ((supportSet R m P).res_comp S T U h g)

/-- The support K-complex of a family of closed sets which commutes with finite unions,
finite intersections and compact neighbourhoods is a homotopy K-sheaf. -/
theorem supportPair_homK [T2Space Y] [LocallyCompactSpace Y] (m : ℤ) (Z : SupportFamily Y P)
    (hempty : Z.set ⟨∅, isCompact_empty⟩ = ∅) (hclosed : ∀ K, IsClosed (Z.set K))
    (hunion : ∀ A B U : KSet Y, U.1 = A.1 ∪ B.1 → Z.set U = Z.set A ∪ Z.set B)
    (hinter : ∀ A B I : KSet Y, I.1 = A.1 ∩ B.1 → Z.set I = Z.set A ∩ Z.set B)
    (hcont : ∀ K : KSet Y, Z.set K = ⋂₀ (Z.set '' {L : KSet Y | K.1 ⊆ interior L.1})) :
    homK (supportPairK R m Z) := by
  have hax := ImplicitAtlas.Full.XP.chain_axioms_proved R m P
  refine ⟨?_, ?_, ?_⟩
  · have h : Acyclic ((supportSet R m P).obj (Z.set ⟨∅, isCompact_empty⟩)) := by
      rw [hempty]
      exact hax.1
    exact h
  · intro A B U I hU hI ha hb ia ib n z a b t
    have key : ∀ (SU SI : Set P), SU = Z.set A ∪ Z.set B → SI = Z.set A ∩ Z.set B →
        ∀ (ha : Z.set A ⊆ SU) (hb : Z.set B ⊆ SU) (ia : SI ⊆ Z.set A) (ib : SI ⊆ Z.set B)
          (z : ((supportSet R m P).obj SU).X n)
          (a : ((supportSet R m P).obj (Z.set A)).X (n-1))
          (b : ((supportSet R m P).obj (Z.set B)).X (n-1))
          (t : ((supportSet R m P).obj SI).X (n-2)),
          ((supportSet R m P).obj SU).d n (n+1) z = 0 →
          ((supportSet R m P).res SU (Z.set A) ha).f n z =
            ((supportSet R m P).obj (Z.set A)).d (n-1) n a →
          ((supportSet R m P).res SU (Z.set B) hb).f n z =
            ((supportSet R m P).obj (Z.set B)).d (n-1) n b →
          ((supportSet R m P).res (Z.set A) SI ia).f (n-1) a -
              ((supportSet R m P).res (Z.set B) SI ib).f (n-1) b +
            ((supportSet R m P).obj SI).d (n-2) (n-1) t = 0 →
          ∃ (y : ((supportSet R m P).obj SU).X (n-1))
            (u : ((supportSet R m P).obj (Z.set A)).X (n-2))
            (v : ((supportSet R m P).obj (Z.set B)).X (n-2))
            (w : ((supportSet R m P).obj SI).X (n-3)),
            ((supportSet R m P).obj SU).d (n-1) n y = z ∧
            ((supportSet R m P).res SU (Z.set A) ha).f (n-1) y -
              ((supportSet R m P).obj (Z.set A)).d (n-2) (n-1) u = a ∧
            ((supportSet R m P).res SU (Z.set B) hb).f (n-1) y -
              ((supportSet R m P).obj (Z.set B)).d (n-2) (n-1) v = b ∧
            ((supportSet R m P).res (Z.set A) SI ia).f (n-2) u -
                ((supportSet R m P).res (Z.set B) SI ib).f (n-2) v +
              ((supportSet R m P).obj SI).d (n-3) (n-2) w = t := by
      rintro SU SI rfl rfl ha hb ia ib z a b t
      exact hax.2.1 (Z.set A) (Z.set B) (hclosed A) (hclosed B) n z a b t
    exact key (Z.set U) (Z.set I) (hunion A B U hU) (hinter A B I hI) (Z.mono U A ha)
      (Z.mono U B hb) (Z.mono A I ia) (Z.mono B I ib) z a b t
  · intro K i
    obtain ⟨k, rfl⟩ : ∃ k, i = k+1 := ⟨i-1, by omega⟩
    set S' : Set (Set P) := Z.set '' {L : KSet Y | K.1 ⊆ interior L.1} with hS'
    have hnb : ∀ (L M : KSet Y), K.1 ⊆ interior L.1 → K.1 ⊆ interior M.1 →
        ∃ N : KSet Y, K.1 ⊆ interior N.1 ∧ N.1 ⊆ L.1 ∧ N.1 ⊆ M.1 := by
      intro L M hL hM
      refine ⟨⟨L.1 ∩ M.1, L.2.inter_right M.2.isClosed⟩, ?_, Set.inter_subset_left,
        Set.inter_subset_right⟩
      show K.1 ⊆ interior (L.1 ∩ M.1)
      rw [interior_inter]
      exact Set.subset_inter hL hM
    have hfam : FilteredClosedFamily S' := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨L, hL, hKL⟩ := exists_compact_superset K.2
        exact ⟨_, ⟨⟨L, hL⟩, hKL, rfl⟩⟩
      · rintro _ ⟨L, _, rfl⟩
        exact hclosed L
      · rintro _ ⟨L, hL, rfl⟩ _ ⟨M, hM, rfl⟩
        obtain ⟨N, hN, hNL, hNM⟩ := hnb L M hL hM
        exact ⟨Z.set N, ⟨N, hN, rfl⟩, Z.mono L N hNL, Z.mono M N hNM⟩
    have hchain : ∀ n : ℤ, (supportSet R m P).chainComparison (Z.set K) S' n :=
      fun n => support_chainComparison R P m S' (Z.set K) (hcont K) hfam n
    refine ⟨(class_surj_cycles (supportPairK R m Z) K _ k).2 ?_,
      (class_inj_cycles (supportPairK R m Z) K _ k).2 ?_⟩
    · intro z hz
      obtain ⟨_, ⟨L, hL, rfl⟩, hKA, b, hb⟩ := (hchain (k+1)).1 z
      have hdb : ((supportSet R m P).res (Z.set L) (Z.set K) hKA).f (k+1+1)
          (((supportSet R m P).obj (Z.set L)).d (k+1) (k+1+1) b) = 0 := by
        rw [← d_comm, hb]
        exact hz
      obtain ⟨_, ⟨M, hM, rfl⟩, g, hg⟩ :=
        (hchain (k+1+1)).2 _ ⟨L, hL, rfl⟩ hKA _ hdb
      obtain ⟨N, hN, hNL, hNM⟩ := hnb L M hL hM
      have hKN : K.1 ⊆ N.1 := hN.trans interior_subset
      refine ⟨N, hN, hKN, ((supportSet R m P).res (Z.set L) (Z.set N) (Z.mono L N hNL)).f
        (k+1) b, ?_, 0, ?_⟩
      · show ((supportSet R m P).obj (Z.set N)).d (k+1) (k+1+1)
          (((supportSet R m P).res (Z.set L) (Z.set N) (Z.mono L N hNL)).f (k+1) b) = 0
        rw [d_comm, ← setRes_res R m g (Z.mono M N hNM), hg, map_zero]
      · rw [map_zero, add_zero]
        exact (setRes_res R m (Z.mono L N hNL) (Z.mono N K hKN) (k+1) b).trans hb
    · rintro _ hL hKL w hw ⟨t, ht⟩
      rename_i L
      obtain ⟨_, ⟨L', hL', rfl⟩, hKA, t', ht'⟩ := (hchain k).1 t
      obtain ⟨I, hI, hIL, hIL'⟩ := hnb L L' hL hL'
      have hKI : K.1 ⊆ I.1 := hI.trans interior_subset
      have hv : ((supportSet R m P).res (Z.set I) (Z.set K) (Z.mono I K hKI)).f (k+1)
          (((supportSet R m P).res (Z.set L) (Z.set I) (Z.mono L I hIL)).f (k+1) w -
            ((supportSet R m P).obj (Z.set I)).d k (k+1)
              (((supportSet R m P).res (Z.set L') (Z.set I) (Z.mono L' I hIL')).f k t')) = 0 := by
        rw [map_sub, ← d_comm, setRes_res, setRes_res, ht', sub_eq_zero]
        exact ht
      obtain ⟨_, ⟨M, hM, rfl⟩, g, hg⟩ :=
        (hchain (k+1)).2 (Z.set I) ⟨I, hI, rfl⟩ (Z.mono I K hKI) _ hv
      obtain ⟨N, hN, hNI, hNM⟩ := hnb I M hI hM
      refine ⟨N, hN, hNI.trans hIL,
        ((supportSet R m P).res (Z.set L') (Z.set N) (Z.mono L' N (hNI.trans hIL'))).f k t', ?_⟩
      have h1 : ((supportSet R m P).res (Z.set I) (Z.set N) (Z.mono I N hNI)).f (k+1)
          (((supportSet R m P).res (Z.set L) (Z.set I) (Z.mono L I hIL)).f (k+1) w -
            ((supportSet R m P).obj (Z.set I)).d k (k+1)
              (((supportSet R m P).res (Z.set L') (Z.set I) (Z.mono L' I hIL')).f k t')) = 0 := by
        rw [← setRes_res R m g (Z.mono M N hNM), hg, map_zero]
      rw [map_sub, ← d_comm, setRes_res, setRes_res, sub_eq_zero] at h1
      exact h1

/-- Degrees far below carry no cohomology, uniformly in the compactum. -/
theorem supportPair_lower (m : ℤ) (Z : SupportFamily Y P) (n : ℕ) [NeZero n] [T2Space P]
    [LocallyCompactSpace P] (h : Charted n P) (hclosed : ∀ K, IsClosed (Z.set K)) :
    CompactCech.lowerVanishing (supportPairK R m Z) := by
  refine ⟨m - ((2*n+1 : ℕ) : ℤ), fun K i hi => ?_⟩
  obtain ⟨j, rfl, hj⟩ : ∃ j : ℕ, i = m - ((j+1 : ℕ) : ℤ) ∧ 2*n ≤ j :=
    ⟨(m - i).toNat - 1, by omega, by omega⟩
  show Subsingleton ↥(((regradeFunctor R m).obj
    (singularPair R (Z.set K)ᶜ)).homology (m - ((j+1 : ℕ) : ℤ)))
  rw [regrade_subsingleton_iff]
  exact subsingleton_singularPair_homology_succ _ j (van_closed R h _ (hclosed K) j hj)

/-! ## The two support families -/

section Relief

variable {M : Type} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
  (X : Set M)

theorem opc_empty : onePointClosure X ⟨∅, isCompact_empty⟩ = ∅ := by
  simp [onePointClosure]

theorem opc_union (A B U : KSet (OnePoint ↥X)) (h : U.1 = A.1 ∪ B.1) :
    onePointClosure X U = onePointClosure X A ∪ onePointClosure X B := by
  unfold onePointClosure
  rw [h, Set.preimage_union, Set.image_union]

theorem opc_inter (A B I : KSet (OnePoint ↥X)) (h : I.1 = A.1 ∩ B.1) :
    onePointClosure X I = onePointClosure X A ∩ onePointClosure X B := by
  unfold onePointClosure
  rw [h, Set.preimage_inter, Set.image_inter Subtype.val_injective]

variable (hX : IsClosed X)
include hX

theorem opc_closed [LocallyCompactSpace ↥X] (K : KSet (OnePoint ↥X)) :
    IsClosed (onePointClosure X K) :=
  hX.isClosedEmbedding_subtypeVal.isClosedMap _ (K.2.isClosed.preimage OnePoint.continuous_coe)

theorem opc_cont [LocallyCompactSpace ↥X] (K : KSet (OnePoint ↥X)) :
    onePointClosure X K =
      ⋂₀ (onePointClosure X '' {L : KSet (OnePoint ↥X) | K.1 ⊆ interior L.1}) := by
  apply Set.Subset.antisymm
  · rintro z hz _ ⟨L, hL, rfl⟩
    exact onePointClosure_mono X L K (hL.trans interior_subset) hz
  · intro z hz
    obtain ⟨L0, hL0, hKL0⟩ := exists_compact_superset K.2
    obtain ⟨u, _, rfl⟩ := hz _ ⟨⟨L0, hL0⟩, hKL0, rfl⟩
    refine ⟨u, ?_, rfl⟩
    by_contra hu
    obtain ⟨L, hL, hKL, hLu⟩ := exists_compact_between K.2
      (isOpen_compl_singleton (x := (OnePoint.some u : OnePoint ↥X)))
      (fun y hy h => hu (show (OnePoint.some u : OnePoint ↥X) ∈ K.1 from h ▸ hy))
    obtain ⟨u', hu', he⟩ := hz _ ⟨⟨L, hL⟩, hKL, rfl⟩
    obtain rfl : u' = u := Subtype.val_injective he
    exact hLu hu' rfl

end Relief

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

open KSheafAux

/-- Pardon A.6.4: under Convention A.0.1, `F•` is a pure homotopy `K`-sheaf. -/
theorem reliefKSheaf :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
      (X N : Set M), IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefHomotopyKSheaf R n X N ∧ ReliefPure R n X N := by
  intro R _ n _ M _ _ _ _ X N hX hN
  haveI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hNc : IsClosed N := hN.2.1
  haveI : LocallyCompactSpace ↥N := hNc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hsrc : homK (supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)) := by
    refine supportPair_homK R _ (reliefSourceFamily X N) ?_ ?_ ?_ ?_ ?_
    · show (Subtype.val : ↥N → M) ⁻¹' onePointClosure X ⟨∅, isCompact_empty⟩ = ∅
      rw [opc_empty, Set.preimage_empty]
    · intro K
      exact (opc_closed X hX K).preimage continuous_subtype_val
    · intro A B U h
      show (Subtype.val : ↥N → M) ⁻¹' onePointClosure X U = _
      rw [opc_union X A B U h, Set.preimage_union]
      rfl
    · intro A B I h
      show (Subtype.val : ↥N → M) ⁻¹' onePointClosure X I = _
      rw [opc_inter X A B I h, Set.preimage_inter]
      rfl
    · intro K
      show (Subtype.val : ↥N → M) ⁻¹' onePointClosure X K = _
      rw [opc_cont X hX K]
      ext y
      constructor
      · rintro h _ ⟨L, hL, rfl⟩
        exact h _ ⟨L, hL, rfl⟩
      · rintro h _ ⟨L, hL, rfl⟩
        exact h _ ⟨L, hL, rfl⟩
  have htgt : homK (supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)) :=
    supportPair_homK R _ (reliefTargetFamily X) (opc_empty X)
      (opc_closed X hX) (opc_union X) (opc_inter X) (opc_cont X hX)
  have hcone : homK (kCone (reliefArrow R n X N)) :=
    (ImplicitAtlas.Full.XP.descent_proved (R := R) (X := OnePoint ↥X)).2.1
      (reliefArrow R n X N) hsrc htgt
  have hK : homK (reliefComplex R n X N) :=
    ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R (OnePoint ↥X)
      (kCone (reliefArrow R n X N)) (-1) hcone
  have hsrcL : CompactCech.lowerVanishing
      (supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)) :=
    supportPair_lower R _ (reliefSourceFamily X N) n (charted_tame n M N hN)
      (fun K => (opc_closed X hX K).preimage continuous_subtype_val)
  have htgtL : CompactCech.lowerVanishing
      (supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)) :=
    supportPair_lower R _ (reliefTargetFamily X) n (charted_manifold n M)
      (opc_closed X hX)
  obtain ⟨N0, h0⟩ := ImplicitAtlas.Full.XP.ConePres.lowerVanishing_kCone
    (reliefArrow R n X N) hsrcL htgtL
  have hweak : weakLower (reliefComplex R n X N) := by
    intro x
    refine ⟨Set.univ, N0 - 1, isOpen_univ, trivial, fun K _ i hi => ?_⟩
    show Subsingleton ↥((shiftComplex ((kCone (reliefArrow R n X N)).obj K) (-1)).homology i)
    rw [subsingleton_shift_neg_one_iff]
    exact h0 K (i-1) (by omega)
  have hstalk := ImplicitAtlas.Full.XP.relief_stalks_proved R n M X N hX hN
  refine ⟨hK, hK, fun x i hi => ?_, hweak⟩
  induction x using OnePoint.rec with
  | infty => exact hstalk.1 i
  | coe x => exact (hstalk.2 x).1 i hi

end ImplicitAtlas.Impl.Full.HA.ReliefConvention

end
