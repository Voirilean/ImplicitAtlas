/-
XT3_FLOER_AUG_FACE_PUSH.

Pardon, arXiv:1309.2370v6, Lemma 5.2.1 & (7.3.7): on the augmented terms, the pushforward
between closed strata (`pushMap`) commutes with the face map (`faceComp`).

Reuses the chain-level pairing naturality and restricted-stratum inclusion machinery from
`AugmentedCoherence.ExtendPush.Main`.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Obstruction
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ExtendPush.Main

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence
namespace FacePush

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.FA.AugmentedCoherence.ExtendPush

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)

/-- The unsigned face map on `relV`, i.e. `faceComponent` for `faceRestrMap`. -/
def faceCore {s u : D.X.Strata X} (h : s ≤ u) :
    relV data X h ⟶ relV data T (faceStratum_mono D.X d h) :=
  faceComponent (closedA data X h) (closedA data T (faceStratum_mono D.X d h))
    (data.units X u) (data.units T (faceStratum D.X d u))
    (Set.range (faceIdx A.index d u)) (data.faceValid d s u h)
    (fun a => data.units T (faceStratum D.X d u) a.val)
    (faceRestrMap data d h) (data.faceCycle d u).val (data.faceCycle d u).closed

/-- The vertexwise face map on one interval of the homotopy diagram. -/
def vertexFace {s u : D.X.Strata X} (h : s ≤ u)
    (I J : Finset (cornerIndex D A.index X u)) (hIJ : I ⊆ J) (n : ℤ)
    (x : ((partialRel (closedA data X h) R I J).obj (fullSupport _)).X n) :
    ((partialRel (closedA data T (faceStratum_mono D.X d h)) R
        (GA.upSet (Set.range (faceIdx A.index d u)) ((faceRestrMap data d h).intervalEmb I))
        (GA.upSet (Set.range (faceIdx A.index d u)) ((faceRestrMap data d h).intervalEmb J))).obj
      (fullSupport _)).X n :=
  (adjoinRel (closedA data T (faceStratum_mono D.X d h)) R (Set.range (faceIdx A.index d u))
      (data.faceValid d s u h)
      ((faceRestrMap data d h).intervalEmb I) ((faceRestrMap data d h).intervalEmb J)
      ((faceRestrMap data d h).intervalEmb.monotone hIJ) (fullSupport _)).f n
    (HA.tensorIn
      ((partialRel ((closedA data T (faceStratum_mono D.X d h)).restrict
          (Set.range (faceIdx A.index d u)) (data.faceValid d s u h)) R
        ((faceRestrMap data d h).intervalEmb I) ((faceRestrMap data d h).intervalEmb J)).obj
          (fullSupport _))
      (vectorMinus R (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet (Set.range (faceIdx A.index d u)) Finset.univ))
      n n 0 (add_zero n)
      ((partialTransport (faceRestrMap data d h) I J _ _
          ((faceRestrMap data d h).mem_intervalEmb I)
          ((faceRestrMap data d h).mem_intervalEmb J) R).f n x ⊗ₜ[R]
        (data.faceCycle d u).val))

/-- `faceCore` evaluated on the summand of a single flag. -/
theorem faceCore_flag {s u : D.X.Strata X} (h : s ≤ u) (m : ℤ) (π : ℕ)
    (σ : HA.BarFlag (Finset (cornerIndex D A.index X u)) π)
    (x : (HA.flagValue (relDiagram (closedA data X h) R (data.units X u)
      (fullSupport _)) σ).X (m + (π : ℤ))) :
    (faceCore data d h).f m
        (HA.flagSumIn (relDiagram (closedA data X h) R (data.units X u)
          (fullSupport _)) π m (HA.flagIn _ π (m + (π : ℤ)) σ x)) =
      HA.flagSumIn (relDiagram (closedA data T (faceStratum_mono D.X d h)) R
          (data.units T (faceStratum D.X d u)) (fullSupport _)) π m
        (HA.flagIn (relDiagram (closedA data T (faceStratum_mono D.X d h)) R
            (data.units T (faceStratum D.X d u)) (fullSupport _)) π (m + (π : ℤ))
          (extendFlag (Set.range (faceIdx A.index d u))
            (pushFlag (faceRestrMap data d h).intervalEmb
              (faceRestrMap data d h).intervalEmb.strictMono σ))
          (vertexFace data d h (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))
            (m + (π : ℤ)) x)) := by
  change (extendVirtualRel (closedA data T (faceStratum_mono D.X d h)) R
      (data.units T (faceStratum D.X d u)) (Set.range (faceIdx A.index d u))
      (data.faceValid d s u h) (fun a => data.units T (faceStratum D.X d u) a.val)
      (fullSupport _)).f m
    ((tensorCycle _ _ (data.faceCycle d u).val (data.faceCycle d u).closed).f m
      (reindexSum (faceRestrMap data d h).intervalEmb
        (faceRestrMap data d h).intervalEmb.strictMono
        (relDiagram ((closedA data T (faceStratum_mono D.X d h)).restrict
          (Set.range (faceIdx A.index d u)) (data.faceValid d s u h)) R
          (fun a => data.units T (faceStratum D.X d u) a.val) (fullSupport _)) m
        (HA.flagSumMap (relDiagramTransport (faceRestrMap data d h) R (data.units X u)
            (fun a => data.units T (faceStratum D.X d u) a.val)) m
          (HA.flagSumIn (relDiagram (closedA data X h) R (data.units X u)
            (fullSupport _)) π m (HA.flagIn _ π (m + (π : ℤ)) σ x))))) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in, reindexSum_in, reindexColumn_in]
  exact extendVirtualRel_flag (closedA data T (faceStratum_mono D.X d h)) R
    (data.units T (faceStratum D.X d u)) (Set.range (faceIdx A.index d u))
    (data.faceValid d s u h) (fun a => data.units T (faceStratum D.X d u) a.val)
    (fullSupport _) m m 0 (add_zero m) π _ _ _

theorem face_codim_diff {s s' : D.X.Strata X} :
    ((faceStratum D.X d s).codim : ℤ) - (faceStratum D.X d s').codim =
      (s.codim : ℤ) - s'.codim := by
  rw [codim_faceStratum, codim_faceStratum]
  push_cast
  ring

theorem face_codim_dim {s s' u : D.X.Strata X} (h : s ≤ s') (h' : s' ≤ u) :
    (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ =
      (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
        ((s.codim : ℤ) - s'.codim) := by
  rw [← face_codim_diff d]
  exact codim_dim T (faceStratum_mono D.X d h) (faceStratum_mono D.X d h')

/-- Vertexwise commutation: the face map commutes with the closed-stratum pushforward on every
interval. -/
theorem vertex_comm {s s' u : D.X.Strata X} (h : s ≤ s') (h' : s' ≤ u)
    (I J : Finset (cornerIndex D A.index X u)) (hIJ : I ⊆ J) (n n' : ℤ)
    (e : n' = n + ((s.codim : ℤ) - s'.codim))
    (x : ((partialRel (closedA data X (h.trans h')) R I J).obj (fullSupport _)).X n) :
    pushComp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) R
        (fullSupport _)
        (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
        (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
        (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim)
        (face_codim_dim d h h')
        (GA.upSet (Set.range (faceIdx A.index d u))
          ((faceRestrMap data d (h.trans h')).intervalEmb I))
        (GA.upSet (Set.range (faceIdx A.index d u))
          ((faceRestrMap data d (h.trans h')).intervalEmb J)) n n' e
        (vertexFace data d (h.trans h') I J hIJ n x) =
      vertexFace data d h' I J hIJ n'
        (pushComp (A.atlas X u) (data.valid X u) R (fullSupport _)
          (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h
          ((s.codim : ℤ) - s'.codim) (codim_dim X h h') I J n n' e x) := by
  let Au := closedA data X (h.trans h')
  let Au' := closedA data X h'
  let Av := closedA data T (faceStratum_mono D.X d (h.trans h'))
  let Av' := closedA data T (faceStratum_mono D.X d h')
  let φ := faceRestrMap data d (h.trans h')
  let φ' := faceRestrMap data d h'
  let K := φ.intervalEmb I
  let M := φ.intervalEmb J
  have hKM : K ⊆ M := φ.intervalEmb.monotone hIJ
  let Sset : Set (cornerIndex D A.index T (faceStratum D.X d u)) :=
    Set.range (faceIdx A.index d u)
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab
      (Finset.univ \ GA.upSet Sset Finset.univ) := ⟨_, rfl⟩
  have hk := codim_dim (A := A) X h h'
  have hk' : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ =
      (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
        ((s.codim : ℤ) - s'.codim) := by
    rw [← face_codim_diff d]
    exact codim_dim T (faceStratum_mono D.X d h) (faceStratum_mono D.X d h')
  have hb : (A.atlas X u).baseStrata.dim ⟨s, h.trans h'⟩ +
        (GA.dimE (A.atlas X u).atlas.lab Finset.univ : ℤ) =
      (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
        (GA.dimE (Av.restrict Sset (data.faceValid d s u (h.trans h'))).lab Finset.univ : ℤ) :=
    φ.total_eq
  have hb' : (A.atlas X u).baseStrata.dim ⟨s', h'⟩ +
        (GA.dimE (A.atlas X u).atlas.lab Finset.univ : ℤ) =
      (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ +
        (GA.dimE (Av'.restrict Sset (data.faceValid d s' u h')).lab Finset.univ : ℤ) :=
    φ'.total_eq
  have hadj : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
        (GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ : ℤ) =
      ((A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
        (GA.dimE (Av.restrict Sset (data.faceValid d s u (h.trans h'))).lab Finset.univ : ℤ)) +
        (c : ℤ) := by
    rw [hcdef]
    exact adjoin_degree Av Sset (data.faceValid d s u (h.trans h'))
  by_cases hn : n ≤ (A.atlas X u).baseStrata.dim ⟨s, h.trans h'⟩ +
      (GA.dimE (A.atlas X u).atlas.lab Finset.univ : ℤ)
  swap
  · have hx : x = 0 := RegradedPairing.high (twistedChains Au R I J (fullSupport _))
      (lt_of_not_le hn) x
    subst hx
    unfold vertexFace
    simp only [map_zero, TensorProduct.zero_tmul]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (A.atlas X u).baseStrata.dim ⟨s, h.trans h'⟩ +
      (GA.dimE (A.atlas X u).atlas.lab Finset.univ : ℤ) - (p : ℤ) = n :=
    ⟨((A.atlas X u).baseStrata.dim ⟨s, h.trans h'⟩ +
      (GA.dimE (A.atlas X u).atlas.lab Finset.univ : ℤ) - n).toNat, by omega⟩
  obtain ⟨xp, rfl⟩ : ∃ xp : (twistedChains Au R I J (fullSupport _)).X p,
      (RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp = x :=
    ⟨(RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).hom x,
      RegradedPairing.repack (twistedChains Au R I J (fullSupport _)) p hp x⟩
  have hc : (GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab
      (Finset.univ \ GA.upSet Sset Finset.univ) : ℤ) - (c : ℤ) = 0 := by
    rw [hcdef]; exact sub_self _
  obtain ⟨z, hz⟩ : ∃ z : (vectorChains R (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet Sset Finset.univ)).X c,
      (RegradedPairing.atDegree (vectorChains R (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet Sset Finset.univ)) c hc).inv z = (data.faceCycle d u).val :=
    ⟨(RegradedPairing.atDegree (vectorChains R (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet Sset Finset.univ)) c hc).hom (data.faceCycle d u).val,
      RegradedPairing.repack (vectorChains R (A.atlas T (faceStratum D.X d u)).atlas.lab
        (Finset.univ \ GA.upSet Sset Finset.univ)) c hc _⟩
  let tw := twistedTransport φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R
  let tw' := twistedTransport φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R
  let fixu := fixStratum (A.atlas X u) (data.valid X u) I J R (fullSupport _)
    (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h
  let fixv := fixStratum (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u))
    (GA.upSet Sset K) (GA.upSet Sset M) R (fullSupport _)
    (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
    (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩) (faceStratum_mono D.X d h)
  have hpb : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
      ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
      (GA.dimE (Av.restrict Sset (data.faceValid d s u (h.trans h'))).lab Finset.univ : ℤ) -
      (p : ℤ) = n := by omega
  have hp2 : (A.atlas X u).baseStrata.dim ⟨s', h'⟩ +
      (GA.dimE (A.atlas X u).atlas.lab Finset.univ : ℤ) - (p : ℤ) = n' := by omega
  have hpb' : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
      ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ +
      (GA.dimE (Av'.restrict Sset (data.faceValid d s' u h')).lab Finset.univ : ℤ) -
      (p : ℤ) = n' := by omega
  have hT : (partialTransport φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R).f n
        ((RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp) =
      (RegradedPairing.atDegree
        (twistedChains (Av.restrict Sset (data.faceValid d s u (h.trans h'))) R K M
          (fullSupport _)) p hpb).inv (tw.f p xp) :=
    regradeMap_eqToHom_rg tw φ.total_eq p hp hpb xp
  have hU : pushComp (A.atlas X u) (data.valid X u) R (fullSupport _)
        (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim) hk I J n n' e
        ((RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp) =
      (RegradedPairing.atDegree (twistedChains Au' R I J (fullSupport _)) p hp2).inv
        (fixu.f p xp) :=
    regradeShift_rg (fun i => (fixu.f i).hom) _ _ n n' (by omega) p hp hp2 xp
  have hT' : (partialTransport φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R).f n'
        ((RegradedPairing.atDegree (twistedChains Au' R I J (fullSupport _)) p hp2).inv
          (fixu.f p xp)) =
      (RegradedPairing.atDegree
        (twistedChains (Av'.restrict Sset (data.faceValid d s' u h')) R K M
          (fullSupport _)) p hpb').inv (tw'.f p (fixu.f p xp)) :=
    regradeMap_eqToHom_rg tw' φ'.total_eq p hp2 hpb' (fixu.f p xp)
  have hadj' : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ +
        (GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ : ℤ) =
      ((A.atlas T (faceStratum D.X d u)).baseStrata.dim
        ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ +
        (GA.dimE (Av'.restrict Sset (data.faceValid d s' u h')).lab Finset.univ : ℤ)) +
        (c : ℤ) := by
    rw [hcdef]
    exact adjoin_degree Av' Sset (data.faceValid d s' u h')
  have hpc : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
      ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ +
      (GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ : ℤ) -
      ((p + c : ℕ) : ℤ) = n := by
    push_cast; omega
  have hpc' : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
      ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ +
      (GA.dimE (A.atlas T (faceStratum D.X d u)).atlas.lab Finset.univ : ℤ) -
      ((p + c : ℕ) : ℤ) = n' := by
    push_cast; omega
  have hL := adjoinRel_rg (R := R) Av Sset (data.faceValid d s u (h.trans h')) K M hKM
    (fullSupport _) n p c hpb hc hpc (tw.f p xp) z
  have hR := adjoinRel_rg (R := R) Av' Sset (data.faceValid d s' u h') K M hKM
    (fullSupport _) n' p c hpb' hc hpc' (tw'.f p (fixu.f p xp)) z
  have hV : vertexFace data d (h.trans h') I J hIJ n
        ((RegradedPairing.atDegree (twistedChains Au R I J (fullSupport _)) p hp).inv xp) =
      (RegradedPairing.atDegree (twistedChains Av R (GA.upSet Sset K) (GA.upSet Sset M)
        (fullSupport _)) (p + c) hpc).inv
        (adjPairing (R := R) Av Sset (data.faceValid d s u (h.trans h')) K M hKM
          (fullSupport _) p c (tw.f p xp) z) := by
    refine Eq.trans ?_ hL
    unfold vertexFace
    exact congrArg₂ (fun w v => (adjoinRel Av R Sset (data.faceValid d s u (h.trans h')) K M hKM
      (fullSupport _)).f n (HA.tensorIn _ _ n n 0 (add_zero n) (w ⊗ₜ[R] v))) hT hz.symm
  have hV' : vertexFace data d h' I J hIJ n'
        ((RegradedPairing.atDegree (twistedChains Au' R I J (fullSupport _)) p hp2).inv
          (fixu.f p xp)) =
      (RegradedPairing.atDegree (twistedChains Av' R (GA.upSet Sset K) (GA.upSet Sset M)
        (fullSupport _)) (p + c) hpc').inv
        (adjPairing (R := R) Av' Sset (data.faceValid d s' u h') K M hKM
          (fullSupport _) p c (tw'.f p (fixu.f p xp)) z) := by
    refine Eq.trans ?_ hR
    unfold vertexFace
    exact congrArg₂ (fun w v => (adjoinRel Av' R Sset (data.faceValid d s' u h') K M hKM
      (fullSupport _)).f n' (HA.tensorIn _ _ n' n' 0 (add_zero n') (w ⊗ₜ[R] v))) hT' hz.symm
  have hW : ∀ w : (twistedChains Av R (GA.upSet Sset K) (GA.upSet Sset M) (fullSupport _)).X
      (p + c),
      pushComp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) R
          (fullSupport _)
          (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
          (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
          (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim) hk'
          (GA.upSet Sset K) (GA.upSet Sset M) n n' e
          ((RegradedPairing.atDegree (twistedChains Av R (GA.upSet Sset K) (GA.upSet Sset M)
            (fullSupport _)) (p + c) hpc).inv w) =
        (RegradedPairing.atDegree (twistedChains Av' R (GA.upSet Sset K) (GA.upSet Sset M)
          (fullSupport _)) (p + c) hpc').inv (fixv.f (p + c) w) := fun w =>
    regradeShift_rg (fun i => (fixv.f i).hom) _ _ n n' (by omega) (p + c) hpc hpc' w
  refine (congrArg (pushComp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u))
    R (fullSupport _)
    (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
    (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
    (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim) hk'
    (GA.upSet Sset K) (GA.upSet Sset M) n n' e) hV).trans ((hW _).trans ?_)
  refine Eq.trans ?_ (congrArg (vertexFace data d h' I J hIJ n') hU).symm
  refine Eq.trans ?_ hV'.symm
  refine congrArg _ ?_
  let F := fixRestr (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) Sset
    (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
    (s' := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩) (faceStratum_mono D.X d h)
    (data.faceValid d s u (h.trans h')) (data.faceValid d s' u h') K M R (fullSupport _)
  have htw : tw ≫ F = fixu ≫ tw' := by
    refine fixedTransport_natural (φ.fin _ _ φ.mem_univ) R _ _ _ _
      (rawTransport φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R) _ _ _ _
      (rawTransport φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R)
      (rawTransport_equivariant φ I J K M (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) R)
      (rawTransport_equivariant φ' I J K M (φ'.mem_intervalEmb I) (φ'.mem_intervalEmb J) R)
      _ _ _ _ ?_
    unfold rawTransport rawStratum
    erw [HA.pairMap_comp, HA.pairMap_comp]
    exact RelativePartial.pairCongr (fun _ => Subtype.ext rfl)
  have htwx : tw'.f p (fixu.f p xp) = F.f p (tw.f p xp) :=
    (ConcreteCategory.congr_hom (congrArg (fun k => k.f p) htw) xp).symm
  rw [htwx]
  exact pairing_natural (R := R) (A.atlas T (faceStratum D.X d u)).atlas.lab Sset
    (supp (Av.restrict Sset (data.faceValid d s u (h.trans h'))) K M (fullSupport _))ᶜ
    (adjoinOldAct Av Sset (data.faceValid d s u (h.trans h')) K M)
    (adjoinOldAct_mapsTo Av Sset (data.faceValid d s u (h.trans h')) K M (fullSupport _))
    (supp Av (GA.upSet Sset K) (GA.upSet Sset M) (fullSupport _))ᶜ
    (adjoinNewAct Av Sset K M) (adjoinNewAct_mapsTo Av Sset K M (fullSupport _))
    (extendDeformation Av Sset (data.faceValid d s u (h.trans h')) K M hKM)
    (extendDeformation_mapsTo Av Sset (data.faceValid d s u (h.trans h')) K M hKM (fullSupport _))
    (fun γ q v => extendDeformation_equivariant Av Sset (data.faceValid d s u (h.trans h'))
      K M hKM q v γ)
    (supp (Av'.restrict Sset (data.faceValid d s' u h')) K M (fullSupport _))ᶜ
    (adjoinOldAct Av' Sset (data.faceValid d s' u h') K M)
    (adjoinOldAct_mapsTo Av' Sset (data.faceValid d s' u h') K M (fullSupport _))
    (supp Av' (GA.upSet Sset K) (GA.upSet Sset M) (fullSupport _))ᶜ
    (adjoinNewAct Av' Sset K M) (adjoinNewAct_mapsTo Av' Sset K M (fullSupport _))
    (extendDeformation Av' Sset (data.faceValid d s' u h') K M hKM)
    (extendDeformation_mapsTo Av' Sset (data.faceValid d s' u h') K M hKM (fullSupport _))
    (fun γ q v => extendDeformation_equivariant Av' Sset (data.faceValid d s' u h') K M hKM q v γ)
    (inclRestr (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) Sset
      (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
      (s' := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩) (faceStratum_mono D.X d h)
      (data.faceValid d s u (h.trans h')) (data.faceValid d s' u h') K M)
    (inclRestr_mapsTo (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) Sset
      (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
      (s' := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩) (faceStratum_mono D.X d h)
      (data.faceValid d s u (h.trans h')) (data.faceValid d s' u h') K M (fullSupport _))
    (inclStratum (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u))
      (GA.upSet Sset K) (GA.upSet Sset M)
      (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
      (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩) (faceStratum_mono D.X d h))
    (fun q hq hq' => hq ((mem_supp_inclStratum (A.atlas T (faceStratum D.X d u))
      (data.valid T (faceStratum D.X d u)) (GA.upSet Sset K) (GA.upSet Sset M)
      (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
      (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩) (faceStratum_mono D.X d h)
      (fullSupport _) q).1 hq'))
    (fun _ _ => Subtype.ext rfl) F fixv (fun _ _ => rfl) (fun _ _ => rfl) p c (tw.f p xp) z

/-- Commutation of `pushOp` and `faceCore` on the total complexes. -/
theorem push_faceCore {s s' u : D.X.Strata X} (h : s ≤ s') (h' : s' ≤ u)
    (m m' : ℤ) (e : m' = m + ((s.codim : ℤ) - s'.codim))
    (x : HA.flagSum (relDiagram (closedA data X (h.trans h')) R (data.units X u)
      (fullSupport _)) m) :
    pushOp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) R
        (data.units T (faceStratum D.X d u)) (fullSupport _)
        (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
        (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
        (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim)
        (face_codim_dim d h h')
        m m' e ((faceCore data d (h.trans h')).f m x) =
      (faceCore data d h').f m'
        (pushOp (A.atlas X u) (data.valid X u) R (data.units X u) (fullSupport _)
          (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h
          ((s.codim : ℤ) - s'.codim) (codim_dim X h h') m m' e x) := by
  have key : (pushOp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) R
        (data.units T (faceStratum D.X d u)) (fullSupport _)
        (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
        (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
        (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim)
        (face_codim_dim d h h') m m' e).comp
        ((faceCore data d (h.trans h')).f m).hom =
      ((faceCore data d h').f m').hom.comp
        (pushOp (A.atlas X u) (data.valid X u) R (data.units X u) (fullSupport _)
          (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h
          ((s.codim : ℤ) - s'.codim) (codim_dim X h h') m m' e) := by
    refine flagSum_linearMap_ext fun π σ y => ?_
    refine (congrArg (pushOp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u))
      R (data.units T (faceStratum D.X d u)) (fullSupport _)
      (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
      (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
      (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim)
      (face_codim_dim d h h') m m' e) (faceCore_flag data d (h.trans h') m π σ y)).trans ?_
    refine (flagShift_in _ _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg ((faceCore data d h').f m')
      (flagShift_in _ _ _ _ _ _ _ _)).symm
    refine Eq.trans ?_ (faceCore_flag data d h' m' π σ _).symm
    refine congrArg (fun w => HA.flagSumIn _ π m' (HA.flagIn _ π (m' + (π : ℤ)) _ w)) ?_
    exact vertex_comm data d h h' (σ 0) (σ (Fin.last π)) (σ.monotone (Fin.zero_le _))
      (m + (π : ℤ)) (m' + (π : ℤ)) (by omega) y
  exact LinearMap.congr_fun key x

end FacePush

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-- §7.3: the face maps commute with the pushforwards between closed strata. -/
theorem facePushComm {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
    {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
    (data : AugmentedFlow.AugmentationData A R) {T X : FlowTriple P} (d : FaceDatum T X)
    {s s' u : D.X.Strata X} (h : s ≤ s') (h' : s' ≤ u) :
    AugmentedFlow.pushMap data X h h' ≫ AugmentedFlow.faceComp data d h' =
      AugmentedFlow.faceComp data d (h.trans h') ≫
        AugmentedFlow.shiftMap (AugmentedFlow.pushMap data T (faceStratum_mono D.X d h)
          (faceStratum_mono D.X d h')) (-1) := by
  by_cases e : s = s'
  · subst e
    rw [pushMap_self, pushMap_self, shiftMap_id, Category.id_comp, Category.comp_id]
  have eT : faceStratum D.X d s ≠ faceStratum D.X d s' :=
    (faceStratum_strictMono d (lt_of_le_of_ne h e)).ne
  rw [pushMap_of_ne data X _ _ e, pushMap_of_ne data T _ _ eT]
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hdiff : ((faceStratum D.X d s).codim : ℤ) - (faceStratum D.X d s').codim =
      (s.codim : ℤ) - s'.codim := FacePush.face_codim_diff d
  have h1 : q - (s.codim : ℤ) = q - (-1) - ((faceStratum D.X d s).codim : ℤ) := by
    rw [codim_faceStratum]; push_cast; ring
  have h2 : q - (s'.codim : ℤ) = q - (-1) - ((faceStratum D.X d s').codim : ℤ) := by
    rw [codim_faceStratum]; push_cast; ring
  have key : ∀ (a b c : ℤ) (ha : q - (s.codim : ℤ) = a) (hb : q - (s'.codim : ℤ) = b)
      (hc : c = (s.codim : ℤ) - s'.codim)
      (hcdim : (A.atlas T (faceStratum D.X d u)).baseStrata.dim
          ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩ =
        (A.atlas T (faceStratum D.X d u)).baseStrata.dim
          ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩ + c)
      (he : b = a + c),
      ((relV data T (faceStratum_mono D.X d h')).XIsoOfEq hb).hom.hom
        (((faceVirtual data d h').f (q - (s'.codim : ℤ))).hom
          (pushOp (A.atlas X u) (data.valid X u) R (data.units X u) (fullSupport _)
            (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim)
            (codim_dim X h h') (q - (s.codim : ℤ)) (q - (s'.codim : ℤ)) (by omega) x)) =
      pushOp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) R
        (data.units T (faceStratum D.X d u)) (fullSupport _)
        (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
        (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
        (faceStratum_mono D.X d h) c hcdim a b he
        (((relV data T (faceStratum_mono D.X d (h.trans h'))).XIsoOfEq ha).hom.hom
          (((faceVirtual data d (h.trans h')).f (q - (s.codim : ℤ))).hom x)) := by
    intro a b c ha hb hc hcdim he
    subst ha hb hc
    change (faceSignValue : ℤ) • ((FacePush.faceCore data d h').f (q - (s'.codim : ℤ))).hom
        (pushOp (A.atlas X u) (data.valid X u) R (data.units X u) (fullSupport _)
          (s := ⟨s, h.trans h'⟩) (t := ⟨s', h'⟩) h ((s.codim : ℤ) - s'.codim)
          (codim_dim X h h') (q - (s.codim : ℤ)) (q - (s'.codim : ℤ)) (by omega) x) =
      pushOp (A.atlas T (faceStratum D.X d u)) (data.valid T (faceStratum D.X d u)) R
        (data.units T (faceStratum D.X d u)) (fullSupport _)
        (s := ⟨faceStratum D.X d s, faceStratum_mono D.X d (h.trans h')⟩)
        (t := ⟨faceStratum D.X d s', faceStratum_mono D.X d h'⟩)
        (faceStratum_mono D.X d h) ((s.codim : ℤ) - s'.codim) hcdim
        (q - (s.codim : ℤ)) (q - (s'.codim : ℤ)) he
        ((faceSignValue : ℤ) • ((FacePush.faceCore data d (h.trans h')).f (q - (s.codim : ℤ))).hom x)
    rw [map_zsmul]
    congr 1
    exact (FacePush.push_faceCore data d h h' (q - (s.codim : ℤ)) (q - (s'.codim : ℤ)) he x).symm
  exact key (q - (-1) - ((faceStratum D.X d s).codim : ℤ))
    (q - (-1) - ((faceStratum D.X d s').codim : ℤ))
    (((faceStratum D.X d s).codim : ℤ) - (faceStratum D.X d s').codim)
    h1 h2 hdiff (codim_dim T (faceStratum_mono D.X d h) (faceStratum_mono D.X d h')) (by omega)

end ImplicitAtlas.Full.FA.AugmentedCoherence
end
