import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualTotal

/-!
Pardon, arXiv:1309.2370v6, (4.2.13)–(4.2.14): the enlargement maps commute with the
pushforwards (4.2.12).

The pushforward vanishes on every flag of positive length, and enlargement preserves the
length of a flag, so only vertices remain.  On a vertex the identity is the interval
identity `adjoinRel_partialPush`, the two weights `1/#Γ_I` agree, and reindexing the
obstruction chains by the virtual dimension `d` gives the Koszul sign `(-1)^(d·j)`.
-/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Generic
variable (R : Type) [CommRing R]

theorem eq_zero_of_isZero {M : ModuleCat.{0} R} (h : IsZero M) (v : M) : v = 0 :=
  congrArg (fun f : M ⟶ M => f.hom v) (h.eq_of_src (𝟙 M) 0)

theorem castX_castX (C : HA.ComplexOf R) {a b : ℤ} (h : a = b) (h' : b = a) (x : C.X a) :
    HA.castX C h' (HA.castX C h x) = x := by
  subst h
  simp [HA.castX]

theorem iso_inv_hom_apply {M N : ModuleCat.{0} R} (e : M ≅ N) (v : M) :
    e.inv.hom (e.hom.hom v) = v :=
  congrArg (fun f : M ⟶ M => f.hom v) e.hom_inv_id

theorem iso_hom_inv_apply {M N : ModuleCat.{0} R} (e : M ≅ N) (v : N) :
    e.hom.hom (e.inv.hom v) = v :=
  congrArg (fun f : N ⟶ N => f.hom v) e.inv_hom_id

/-- Linear maps out of a total degree of a homotopy colimit agree if they agree on every
flag. -/
theorem flagSum_ext {P : Type} [PartialOrder P] [Fintype P] [DecidableEq P] {F : HA.Diagram R P} {q : ℤ}
    {M : Type} [AddCommGroup M] [Module R M] (f f' : HA.flagSum F q →ₗ[R] M)
    (H : ∀ (p : ℕ) (σ : HA.BarFlag P p) (w : (HA.flagValue F σ).X (q + (p : ℤ))),
      f (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ w)) =
        f' (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ w))) :
    f = f' := by
  refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
    LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply]
  unfold HA.flagSumIn HA.flagIn at H
  convert H p σ w

/-- Reindexing from the grading of the partial cochains to the grading of (4.2.7). -/
theorem shift_apply (d m n : ℤ) (C : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ)
    (ha : (chainIndex (d + m)).f k = d + n) (ha0 : (chainIndex m).f k = n)
    (v : ((HA.regradeFunctor R (d + m)).obj C).X (d + n)) :
    ((Offset.map d m (𝟙 C)).f n).hom v =
      ((C.extendXIso (chainIndex m) ha0).inv).hom
        (((C.extendXIso (chainIndex (d + m)) ha).hom).hom v) := by
  have hk : (m - n).toNat = k := by
    change m - (k : ℤ) = n at ha0
    omega
  subst hk
  have h : n ≤ m := by
    change m - (((m - n).toNat : ℕ) : ℤ) = n at ha0
    omega
  change (Offset.component d m (𝟙 C) n).hom v = _
  unfold Offset.component
  rw [dif_pos h]
  rfl

end Generic

section Product
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (S : Set ι) [Fintype ↥S]

/-- `adjoinVectorAt_shift` with all degrees as free variables. -/
theorem product_transport (d : ℤ)
    (hk : (d + (GA.dimE L Finset.univ : ℤ)) =
      (d + (GA.dimE (L.restrict S) Finset.univ : ℤ)) +
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
    (hk' : (GA.dimE L Finset.univ : ℤ) =
      (GA.dimE (L.restrict S) Finset.univ : ℤ) +
        (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ))
    (p q : ℕ) (x : (vectorChains R (L.restrict S) Finset.univ).X p)
    (y : (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q)
    (a b c a0 b0 : ℤ)
    (ha : (chainIndex (d + (GA.dimE L Finset.univ : ℤ))).f (p + q) = a)
    (hb : (chainIndex (d + (GA.dimE (L.restrict S) Finset.univ : ℤ))).f p = b)
    (hc : (chainIndex
      (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f q = c)
    (hbc : b + c = a)
    (ha0 : (chainIndex (GA.dimE L Finset.univ : ℤ)).f (p + q) = a0)
    (hb0 : (chainIndex (GA.dimE (L.restrict S) Finset.univ : ℤ)).f p = b0)
    (hbc0 : b0 + c = a0) :
    (((vectorChains R L Finset.univ).extendXIso _ ha).hom).hom
        (((adjoinVectorAt R L S _ _ _ hk).f a).hom
          (HA.tensorIn
            ((HA.regradeFunctor R (d + (GA.dimE (L.restrict S) Finset.univ : ℤ))).obj
              (vectorChains R (L.restrict S) Finset.univ))
            ((HA.regradeFunctor R
                (GA.dimE L (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).obj
              (vectorChains R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
            a b c hbc
            ((((vectorChains R (L.restrict S) Finset.univ).extendXIso _ hb).inv).hom x ⊗ₜ[R]
              (((vectorChains R L
                (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso _ hc).inv).hom
                y))) =
      HA.shiftSign R (d * c) •
        (((vectorChains R L Finset.univ).extendXIso _ ha0).hom).hom
          (((vectorProduct R L S).f a0).hom
            (HA.tensorIn (vectorMinus R (L.restrict S) Finset.univ)
              (vectorMinus R L (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              a0 b0 c hbc0
              ((((vectorChains R (L.restrict S) Finset.univ).extendXIso _ hb0).inv).hom x ⊗ₜ[R]
                (((vectorChains R L
                  (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso _ hc).inv).hom
                  y))) := by
  subst ha hb hc ha0 hb0
  exact adjoinVectorAt_shift R L S d hk hk' p q x y

end Product

section Push
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R]
  (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)

/-- The vertex weight of `upSet I` in the full atlas is that of `I` in the sub-atlas. -/
theorem weight_eq (h : GA.UnitsAt A.lab R) (u : GA.UnitsAt (A.restrict S g).lab R)
    (I : Finset ↥S) :
    transitionWeight A.lab R h (GA.upSet S I) ∅ =
      transitionWeight (A.restrict S g).lab R u I ∅ := by
  have hc : Nat.card (GA.Gamma A.lab (GA.upSet S I)) =
      Nat.card (GA.Gamma (A.restrict S g).lab I) := by
    rw [gamma_card_product, gamma_card_product]
    unfold GA.upSet
    rw [Finset.prod_map]
    rfl
  have h1 := weight_empty_mul_card A R h (GA.upSet S I)
  have h2 := weight_empty_mul_card (A.restrict S g) R u I
  rw [hc] at h1
  calc transitionWeight A.lab R h (GA.upSet S I) ∅
      = transitionWeight A.lab R h (GA.upSet S I) ∅ *
          (transitionWeight (A.restrict S g).lab R u I ∅ *
            (Nat.card (GA.Gamma (A.restrict S g).lab I) : R)) := by
        rw [h2, mul_one]
    _ = transitionWeight (A.restrict S g).lab R u I ∅ := by
        rw [mul_left_comm, h1, mul_one]

/-- The square (4.2.14) over (4.2.7) on one interval `[I, I]`. -/
theorem interval_push (I : Finset ↥S) (n i j : ℤ) (hij : i + j = n)
    (w : ((partialRel (A.restrict S g) R I I).obj (fullSupport X)).X (d + i))
    (z : (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X j) :
    ((ImplicitAtlas.Full.VA.partialPush A R (GA.upSet S I) (GA.upSet S I)).f n).hom
        (((adjoinRel A R S g I I (Finset.Subset.refl I) (fullSupport X)).f (d + n)).hom
          (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (d + n) (d + i) j (by omega) (w ⊗ₜ[R] z))) =
      HA.shiftSign R (d * j) •
        ((vectorProduct R A.lab S).f n).hom
          (HA.tensorIn (vectorMinus R (A.restrict S g).lab Finset.univ)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij (((ImplicitAtlas.Full.VA.partialPush (A.restrict S g) R I I).f i).hom w ⊗ₜ[R] z)) := by
  have hdim : (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) +
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) =
      (GA.dimE A.lab Finset.univ : ℤ) := by
    exact_mod_cast adjoin_dimE A.lab S
  have hk : (d + (GA.dimE A.lab Finset.univ : ℤ)) =
      (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)) +
        (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) := by
    omega
  have hP : ImplicitAtlas.Full.VA.partialPush A R (GA.upSet S I) (GA.upSet S I) =
      Offset.translateMap d (ImplicitAtlas.Full.VA.partialPushUnshifted A R (GA.upSet S I) (GA.upSet S I)) ≫
        Offset.map d (GA.dimE A.lab Finset.univ : ℤ) (𝟙 (vectorChains R A.lab Finset.univ)) := by
    unfold ImplicitAtlas.Full.VA.partialPush ImplicitAtlas.Full.VA.partialPushUnshifted
    rw [Offset.map_precomp, Category.comp_id]
  have hP' : ImplicitAtlas.Full.VA.partialPush (A.restrict S g) R I I =
      Offset.translateMap d (ImplicitAtlas.Full.VA.partialPushUnshifted (A.restrict S g) R I I) ≫
        Offset.map d (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)
          (𝟙 (vectorChains R (A.restrict S g).lab Finset.univ)) := by
    unfold ImplicitAtlas.Full.VA.partialPush ImplicitAtlas.Full.VA.partialPushUnshifted
    rw [Offset.map_precomp, Category.comp_id]
  have hnat : ((ImplicitAtlas.Full.VA.partialPushUnshifted A R (GA.upSet S I) (GA.upSet S I)).f (d + n)).hom
      (((adjoinRel A R S g I I (Finset.Subset.refl I) (fullSupport X)).f (d + n)).hom
        (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (d + n) (d + i) j (by omega) (w ⊗ₜ[R] z))) =
      ((adjoinVectorAt R A.lab S _ _ _ hk).f (d + n)).hom
        (HA.tensorIn
          ((HA.regradeFunctor R
            (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).obj
            (vectorChains R (A.restrict S g).lab Finset.univ))
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (d + n) (d + i) j (by omega)
          (((ImplicitAtlas.Full.VA.partialPushUnshifted (A.restrict S g) R I I).f (d + i)).hom w ⊗ₜ[R] z)) := by
    refine (congrArg (fun f => (f.f (d + n)).hom
      (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
        (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
        (d + n) (d + i) j (by omega) (w ⊗ₜ[R] z)))
      (adjoinRel_partialPush A R S g I I (Finset.Subset.refl I) hk)).trans ?_
    exact congrArg (fun t => ((adjoinVectorAt R A.lab S _ _ _ hk).f (d + n)).hom t)
      (HA.tensorMapAux_in (ImplicitAtlas.Full.VA.partialPushUnshifted (A.restrict S g) R I I)
        (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
        (d + n) (d + i) j (by omega) w z)
  rw [hP, hP']
  change ((Offset.map d (GA.dimE A.lab Finset.univ : ℤ)
        (𝟙 (vectorChains R A.lab Finset.univ))).f n).hom
      (((ImplicitAtlas.Full.VA.partialPushUnshifted A R (GA.upSet S I) (GA.upSet S I)).f (d + n)).hom
        (((adjoinRel A R S g I I (Finset.Subset.refl I) (fullSupport X)).f (d + n)).hom
          (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (d + n) (d + i) j (by omega) (w ⊗ₜ[R] z)))) =
    HA.shiftSign R (d * j) •
      ((vectorProduct R A.lab S).f n).hom
        (HA.tensorIn (vectorMinus R (A.restrict S g).lab Finset.univ)
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)) n i j hij
          (((Offset.map d (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)
              (𝟙 (vectorChains R (A.restrict S g).lab Finset.univ))).f i).hom
            (((ImplicitAtlas.Full.VA.partialPushUnshifted (A.restrict S g) R I I).f (d + i)).hom w) ⊗ₜ[R] z))
  rw [hnat]
  generalize ((ImplicitAtlas.Full.VA.partialPushUnshifted (A.restrict S g) R I I).f (d + i)).hom w = v
  by_cases hi : (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) < i
  · have hv : v = 0 := eq_zero_of_isZero R
      (HA.regrade_isZero_of_lt R _ (d + i) _ (by omega)) v
    subst hv
    simp only [map_zero, TensorProduct.zero_tmul, smul_zero]
  by_cases hj : (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) < j
  · have hz : z = 0 := eq_zero_of_isZero R (vectorMinus_zero R A.lab _ j (by omega)) z
    subst hz
    simp only [map_zero, TensorProduct.tmul_zero, smul_zero]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) - p = i :=
    ⟨((GA.dimE (A.restrict S g).lab Finset.univ : ℤ) - i).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ,
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - q = j :=
    ⟨((GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ) - j).toNat,
      by omega⟩
  have hb : (chainIndex (d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ))).f p = d + i := by
    change d + (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) - (p : ℤ) = d + i
    omega
  have hb0 : (chainIndex (GA.dimE (A.restrict S g).lab Finset.univ : ℤ)).f p = i := hp
  have hc : (chainIndex
      (GA.dimE A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) : ℤ)).f q = j := hq
  have ha : (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).f (p + q) = d + n := by
    change d + (GA.dimE A.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) = d + n
    push_cast
    omega
  have ha0 : (chainIndex (GA.dimE A.lab Finset.univ : ℤ)).f (p + q) = n := by
    change (GA.dimE A.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ) = n
    push_cast
    omega
  obtain ⟨x, hx⟩ : ∃ x : (vectorChains R (A.restrict S g).lab Finset.univ).X p,
      v = (((vectorChains R (A.restrict S g).lab Finset.univ).extendXIso _ hb).inv).hom x :=
    ⟨_, (iso_inv_hom_apply R
      ((vectorChains R (A.restrict S g).lab Finset.univ).extendXIso _ hb) v).symm⟩
  obtain ⟨y, hy⟩ : ∃ y :
      (vectorChains R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X q,
      z = (((vectorChains R A.lab
        (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso _ hc).inv).hom y :=
    ⟨_, (iso_inv_hom_apply R ((vectorChains R A.lab
      (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).extendXIso _ hc) z).symm⟩
  have hx' : (((vectorChains R (A.restrict S g).lab Finset.univ).extendXIso _ hb).hom).hom v
      = x := by
    rw [hx]
    exact iso_hom_inv_apply R _ x
  have key := product_transport R A.lab S d hk hdim.symm p q x y (d + n) (d + i) j n i
    ha hb hc (by omega) ha0 hb0 hij
  rw [shift_apply R d (GA.dimE A.lab Finset.univ : ℤ) n _ (p + q) ha ha0,
    shift_apply R d (GA.dimE (A.restrict S g).lab Finset.univ : ℤ) i _ p hb hb0, hx', hx, hy]
  refine (congrArg (fun t => (((vectorChains R A.lab Finset.univ).extendXIso _ ha0).inv).hom t)
    key).trans ?_
  rw [map_smul]
  exact congrArg (fun t => HA.shiftSign R (d * j) • t)
    (iso_inv_hom_apply R ((vectorChains R A.lab Finset.univ).extendXIso _ ha0) _)

theorem square (h : GA.UnitsAt A.lab R) (u : GA.UnitsAt (A.restrict S g).lab R) :
    EnlargementPushStatement A R S g h u := by
  intro n i j hij x z
  have key : ∀ (p : ℕ) (σ : HA.BarFlag (Finset ↥S) p)
      (w : (HA.flagValue (relDiagram (A.restrict S g) R u (fullSupport X)) σ).X
        (d + i + (p : ℤ))),
      ((ImplicitAtlas.Full.VA.virtualPush A R h).f n).hom
          (((extendVirtualRel A R h S g u (fullSupport X)).f (d + n)).hom
            (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj (fullSupport X))
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (d + n) (d + i) j (by omega)
              (HA.flagSumIn (relDiagram (A.restrict S g) R u (fullSupport X)) p (d + i)
                (HA.flagIn (relDiagram (A.restrict S g) R u (fullSupport X)) p
                  (d + i + (p : ℤ)) σ w) ⊗ₜ[R] z))) =
        HA.shiftSign R (d * j) •
          ((vectorProduct R A.lab S).f n).hom
            (HA.tensorIn (vectorMinus R (A.restrict S g).lab Finset.univ)
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              n i j hij
              (((ImplicitAtlas.Full.VA.virtualPush (A.restrict S g) R u).f i).hom
                (HA.flagSumIn (relDiagram (A.restrict S g) R u (fullSupport X)) p (d + i)
                  (HA.flagIn (relDiagram (A.restrict S g) R u (fullSupport X)) p
                    (d + i + (p : ℤ)) σ w)) ⊗ₜ[R] z)) := by
    intro p σ w
    cases p with
    | succ m =>
      refine (congrArg (((ImplicitAtlas.Full.VA.virtualPush A R h).f n).hom)
        (extendVirtualRel_flag A R h S g u (fullSupport X) (d + n) (d + i) j (by omega)
          (m + 1) σ w z)).trans ?_
      refine (ImplicitAtlas.Full.VA.virtualPush_positive A R h n m _).trans ?_
      have h0 := ImplicitAtlas.Full.VA.virtualPush_positive (A.restrict S g) R u i m
        (HA.flagIn (relDiagram (A.restrict S g) R u (fullSupport X)) (m + 1)
          (d + i + ((m + 1 : ℕ) : ℤ)) σ w)
      rw [h0, TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]
    | zero =>
      obtain ⟨I, hI⟩ : ∃ I, σ = HA.vertexFlag I := by
        refine ⟨σ 0, DFunLike.ext _ _ fun k => ?_⟩
        have hk0 : k = 0 := Fin.eq_zero k
        subst hk0
        rfl
      subst hI
      obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ((partialRel (A.restrict S g) R I I).obj (fullSupport X)).X
          (d + i),
          ((HA.vertexIncl (relDiagram (A.restrict S g) R u (fullSupport X)) I).f (d + i)).hom
              w₀ =
            HA.flagSumIn (relDiagram (A.restrict S g) R u (fullSupport X)) 0 (d + i)
              (HA.flagIn (relDiagram (A.restrict S g) R u (fullSupport X)) 0
                (d + i + ((0 : ℕ) : ℤ)) (HA.vertexFlag I) w) := by
        refine ⟨HA.castX (HA.flagValue (relDiagram (A.restrict S g) R u (fullSupport X))
          (HA.vertexFlag I)) (by simp) w, ?_⟩
        show HA.vertexInclAux (relDiagram (A.restrict S g) R u (fullSupport X)) I (d + i) _ = _
        unfold HA.vertexInclAux
        exact congrArg (fun t => HA.flagSumIn (relDiagram (A.restrict S g) R u (fullSupport X))
          0 (d + i) (HA.flagIn (relDiagram (A.restrict S g) R u (fullSupport X)) 0
            (d + i + ((0 : ℕ) : ℤ)) (HA.vertexFlag I) t))
          (castX_castX R _ _ _ w)
      rw [← hw₀]
      have htm : HA.tensorIn ((virtualRel (A.restrict S g) R u).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (d + n) (d + i) j (by omega)
            (((HA.vertexIncl (relDiagram (A.restrict S g) R u (fullSupport X)) I).f
              (d + i)).hom w₀ ⊗ₜ[R] z) =
          ((HA.tensorMap (HA.vertexIncl (relDiagram (A.restrict S g) R u (fullSupport X)) I)
              (𝟙 (vectorMinus R A.lab
                (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))).f (d + n)).hom
            (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (d + n) (d + i) j (by omega) (w₀ ⊗ₜ[R] z)) := by
        exact (HA.tensorMapAux_in
          (HA.vertexIncl (relDiagram (A.restrict S g) R u (fullSupport X)) I)
          (𝟙 (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)))
          (d + n) (d + i) j (by omega) w₀ z).symm
      have hext := congrArg (fun f => (f.f (d + n)).hom
        (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
          (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
          (d + n) (d + i) j (by omega) (w₀ ⊗ₜ[R] z)))
        (extendVirtualRel_vertex A R h S g u (fullSupport X) I)
      have hpush := congrArg (fun f => (f.f n).hom
        (((adjoinRel A R S g I I (Finset.Subset.refl I) (fullSupport X)).f (d + n)).hom
          (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (d + n) (d + i) j (by omega) (w₀ ⊗ₜ[R] z))))
        (ImplicitAtlas.Full.VA.virtualPush_vertex A R h (GA.upSet S I))
      have hpush' : ((ImplicitAtlas.Full.VA.virtualPush (A.restrict S g) R u).f i).hom
            (((HA.vertexIncl (relDiagram (A.restrict S g) R u (fullSupport X)) I).f
              (d + i)).hom w₀) =
          transitionWeight (A.restrict S g).lab R u I ∅ •
            ((ImplicitAtlas.Full.VA.partialPush (A.restrict S g) R I I).f i).hom w₀ :=
        congrArg (fun f => (f.f i).hom w₀) (ImplicitAtlas.Full.VA.virtualPush_vertex (A.restrict S g) R u I)
      rw [htm]
      refine (congrArg (((ImplicitAtlas.Full.VA.virtualPush A R h).f n).hom) hext).trans ?_
      refine hpush.trans ?_
      change transitionWeight A.lab R h (GA.upSet S I) ∅ •
        ((ImplicitAtlas.Full.VA.partialPush A R (GA.upSet S I) (GA.upSet S I)).f n).hom
          (((adjoinRel A R S g I I (Finset.Subset.refl I) (fullSupport X)).f (d + n)).hom
            (HA.tensorIn ((partialRel (A.restrict S g) R I I).obj (fullSupport X))
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (d + n) (d + i) j (by omega) (w₀ ⊗ₜ[R] z))) = _
      rw [hpush', weight_eq A R S g h u I, interval_push A R S g I n i j hij w₀ z,
        ← TensorProduct.smul_tmul', map_smul, map_smul, smul_comm]
  obtain ⟨f, hf⟩ : ∃ f : HA.flagSum (relDiagram (A.restrict S g) R u (fullSupport X)) (d + i) →ₗ[R]
      (vectorMinus R A.lab Finset.univ).X n,
      ∀ y, f y = ((ImplicitAtlas.Full.VA.virtualPush A R h).f n).hom
        (((extendVirtualRel A R h S g u (fullSupport X)).f (d + n)).hom
          (HA.tensorIn ((virtualRel (A.restrict S g) R u).obj (fullSupport X))
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            (d + n) (d + i) j (by omega) (y ⊗ₜ[R] z))) :=
    ⟨((ImplicitAtlas.Full.VA.virtualPush A R h).f n).hom.comp
        ((((extendVirtualRel A R h S g u (fullSupport X)).f (d + n)).hom).comp
          ((HA.tensorIn ((virtualRel (A.restrict S g) R u).obj (fullSupport X))
              (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
              (d + n) (d + i) j (by omega)).comp
            ((TensorProduct.mk R _ _).flip z))), fun _ => rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f' : HA.flagSum (relDiagram (A.restrict S g) R u (fullSupport X)) (d + i) →ₗ[R]
      (vectorMinus R A.lab Finset.univ).X n,
      ∀ y, f' y = HA.shiftSign R (d * j) •
        ((vectorProduct R A.lab S).f n).hom
          (HA.tensorIn (vectorMinus R (A.restrict S g).lab Finset.univ)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij
            (((ImplicitAtlas.Full.VA.virtualPush (A.restrict S g) R u).f i).hom y ⊗ₜ[R] z)) :=
    ⟨HA.shiftSign R (d * j) •
      (((vectorProduct R A.lab S).f n).hom.comp
        ((HA.tensorIn (vectorMinus R (A.restrict S g).lab Finset.univ)
            (vectorMinus R A.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι))
            n i j hij).comp
          (((TensorProduct.mk R _ _).flip z).comp
            ((ImplicitAtlas.Full.VA.virtualPush (A.restrict S g) R u).f i).hom))), fun _ => rfl⟩
  have H : f = f' := flagSum_ext R f f' fun p σ w => by
    rw [hf, hf']
    exact key p σ w
  exact (hf x).symm.trans ((LinearMap.congr_fun H x).trans (hf' x))

end Push

/-- (4.2.14) is compatible with the pushforwards (4.2.12). -/
theorem proved {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (u : GA.UnitsAt (A.restrict S g).lab R) : EnlargementPushStatement A R S g h u :=
  square A R S g h u

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush
end
