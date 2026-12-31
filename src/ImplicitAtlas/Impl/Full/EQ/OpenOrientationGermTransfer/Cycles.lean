import ImplicitAtlas.Specs.Full.EQ.OpenOrientationPieces
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Sheaf

/-!
Pardon A.6.2, (A.6.7). Push the two components of a relative cycle along an
open chart embedding. The chain computations adapt TransportSheaf.Sheaf:
injectivity replaces invertibility, and only the forward map is used.
-/

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.EQ.OpenOrientation
open ImplicitAtlas.Full.HA.Impl.LocalCross (mapsTo_punctured)
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
  (chain_comm pairMap_eq isClassOf_push pushed_heq)

noncomputable section
namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

section Cycles

variable {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {X X' : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {d d' : ℤ}
  {A : GA.Atlas X ι d} {A' : GA.Atlas X' ι' d'} {I : Finset ι} {I' : Finset ι'}

/-- The map of boundary subsets induced by a boundary-preserving map of regular loci. -/
def bdMap (χ : C(A.Regular I, A'.Regular I'))
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I') :
    C(↥(GA.bdSet A I), ↥(GA.bdSet A' I')) :=
  ⟨fun y => ⟨χ y.1, (hbd y.1).1 y.2⟩, (χ.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapsTo_bdMap (χ : C(A.Regular I, A'.Regular I'))
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1) :
    Set.MapsTo (bdMap χ hbd) (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ :=
  fun y hy h => hy ((hK y.1).2 h)

theorem mapsTo_regMap (χ : C(A.Regular I, A'.Regular I'))
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1) :
    Set.MapsTo χ K.1ᶜ K'.1ᶜ :=
  fun y hy h => hy ((hK y).2 h)

theorem push_cycle (χ : C(A.Regular I, A'.Regular I'))
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I ℤ K) :
    ∃ cc : GA.ReliefCycle A' I' ℤ K',
      HEq ((HA.pairMap ℤ (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ (bdMap χ hbd)
          (mapsTo_bdMap χ hbd K K' hK)).f (GA.regDim A I - 1) c.bdChain) cc.bdChain ∧
        HEq ((HA.pairMap ℤ K.1ᶜ K'.1ᶜ χ
          (mapsTo_regMap χ K K' hK)).f (GA.regDim A I) c.chain) cc.chain := by
  let fP := HA.pairMap ℤ (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ (bdMap χ hbd)
    (mapsTo_bdMap χ hbd K K' hK)
  let fQ := HA.pairMap ℤ K.1ᶜ K'.1ᶜ χ
    (mapsTo_regMap χ K K' hK)
  let iP := HA.pairMap ℤ (GA.reliefBdSet A I K)ᶜ K.1ᶜ (GA.bdSetIncl A I) (fun _ hy => hy)
  let iP' := HA.pairMap ℤ (GA.reliefBdSet A' I' K')ᶜ K'.1ᶜ (GA.bdSetIncl A' I') (fun _ hy => hy)
  have sq : fP ≫ iP' = iP ≫ fQ := by
    simp only [fP, fQ, iP, iP']
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact pairMap_eq (R := ℤ) _ _ (ContinuousMap.ext fun _ => rfl) _ _
  have h1 : (HA.singularPair ℤ (GA.reliefBdSet A' I' K')ᶜ).d (GA.regDim A I - 1)
      ((ComplexShape.down ℕ).next (GA.regDim A I - 1))
      (fP.f (GA.regDim A I - 1) c.bdChain) = 0 := by
    rw [chain_comm fP, c.bd_closed, map_zero]
  have h2 : (HA.singularPair ℤ K'.1ᶜ).d (GA.regDim A I) (GA.regDim A I - 1)
        (fQ.f (GA.regDim A I) c.chain) =
      -(iP'.f (GA.regDim A I - 1) (fP.f (GA.regDim A I - 1) c.bdChain)) := by
    rw [chain_comm fQ, c.boundary_eq, map_neg]
    exact congrArg Neg.neg
      (congrArg (fun m => m.f (GA.regDim A I - 1) c.bdChain) sq).symm
  have mk : ∀ (n : ℕ) (b : (HA.singularPair ℤ (GA.reliefBdSet A' I' K')ᶜ).X (n - 1))
      (q : (HA.singularPair ℤ K'.1ᶜ).X n),
      (HA.singularPair ℤ (GA.reliefBdSet A' I' K')ᶜ).d (n - 1)
        ((ComplexShape.down ℕ).next (n - 1)) b = 0 →
      (HA.singularPair ℤ K'.1ᶜ).d n (n - 1) q = -(iP'.f (n - 1) b) →
      n = GA.regDim A' I' →
      ∃ (b' : (HA.singularPair ℤ (GA.reliefBdSet A' I' K')ᶜ).X (GA.regDim A' I' - 1))
        (q' : (HA.singularPair ℤ K'.1ᶜ).X (GA.regDim A' I')),
        HEq b b' ∧ HEq q q' ∧
        (HA.singularPair ℤ (GA.reliefBdSet A' I' K')ᶜ).d (GA.regDim A' I' - 1)
          ((ComplexShape.down ℕ).next (GA.regDim A' I' - 1)) b' = 0 ∧
        (HA.singularPair ℤ K'.1ᶜ).d (GA.regDim A' I') (GA.regDim A' I' - 1) q' =
          -(iP'.f (GA.regDim A' I' - 1) b') := by
    intro n b q hb hq hnn
    subst hnn
    exact ⟨b, q, HEq.rfl, HEq.rfl, hb, hq⟩
  obtain ⟨b', q', hb, hq, k1, k2⟩ := mk _ _ _ h1 h2 hn
  exact ⟨{ bdChain := b', chain := q', bd_closed := k1, boundary_eq := k2 }, hb, hq⟩

theorem push_pointBd (χ : C(A.Regular I, A'.Regular I'))
    (β : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' I'))
    (iβ : Function.Injective β) (hβ : ∀ y, (β y).val = χ y.val)
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I ℤ K) (cc : GA.ReliefCycle A' I' ℤ K')
    (hcb : HEq ((HA.pairMap ℤ (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ (bdMap χ hbd)
      (mapsTo_bdMap χ hbd K K' hK)).f (GA.regDim A I - 1) c.bdChain) cc.bdChain)
    (z : A.Regular I) (hb : z.val ∈ A.charts.bd I) (hz : z ∈ K.1) (z' : A'.Regular I')
    (hb' : z'.val ∈ A'.charts.bd I') (hz' : z' ∈ K'.1) (hz1 : β ⟨z, hb⟩ = ⟨z', hb'⟩) :
    HEq ((HA.pairMap ℤ ({⟨z, hb⟩} : Set (GA.BoundaryRegular A I))ᶜ
        ({⟨z', hb'⟩} : Set (GA.BoundaryRegular A' I'))ᶜ
        β
        (mapsTo_punctured β iβ _ _ hz1)).f (GA.regDim A I - 1) (c.pointBdChain z hb hz))
      (cc.pointBdChain z' hb' hz') := by
  have h1 := GA.mapsTo_bd_singleton (K := K) z hb hz
  have h2 := mapsTo_punctured β iβ (⟨z, hb⟩ : GA.BoundaryRegular A I) ⟨z', hb'⟩ hz1
  have h3 := mapsTo_bdMap χ hbd K K' hK
  have h4 := GA.mapsTo_bd_singleton (K := K') z' hb' hz'
  have e1 := HA.pairMap_comp ℤ _ _ _ (GA.bdSetIdent A I)
    β h1 h2
  have e2 := HA.pairMap_comp ℤ _ _ _ (bdMap χ hbd) (GA.bdSetIdent A' I') h3 h4
  have e3 := pairMap_eq (R := ℤ) (GA.reliefBdSet A I K)ᶜ
    ({⟨z', hb'⟩} : Set (GA.BoundaryRegular A' I'))ᶜ
    (f := β.comp
      (GA.bdSetIdent A I))
    (g := (GA.bdSetIdent A' I').comp (bdMap χ hbd))
    (ContinuousMap.ext fun y => Subtype.ext (hβ ⟨y.1, y.2⟩)) (fun _ hx => h2 (h1 hx))
    (fun _ hx => h4 (h3 hx))
  exact pushed_heq (R := ℤ) _ _ _ _ (e1.trans (e3.trans e2.symm)) (congrArg (· - 1) hn)
    c.bdChain cc.bdChain hcb

theorem push_point (χ : C(A.Regular I, A'.Regular I'))
    (iχ : Function.Injective χ) (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I ℤ K) (cc : GA.ReliefCycle A' I' ℤ K')
    (hcc : HEq ((HA.pairMap ℤ K.1ᶜ K'.1ᶜ χ
      (mapsTo_regMap χ K K' hK)).f (GA.regDim A I) c.chain) cc.chain)
    (z : A.Regular I) (hz : z ∈ K.1) (z' : A'.Regular I') (hz' : z' ∈ K'.1) (h : χ z = z') :
    HEq ((HA.pairMap ℤ ({z}ᶜ : Set (A.Regular I)) ({z'}ᶜ : Set (A'.Regular I'))
        χ (mapsTo_punctured χ iχ _ _ h)).f
        (GA.regDim A I) (c.pointChain z hz))
      (cc.pointChain z' hz') := by
  have sq3 : HA.pairMap ℤ K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (GA.mapsTo_compl_singleton z hz) ≫
      HA.pairMap ℤ ({z}ᶜ : Set (A.Regular I)) ({z'}ᶜ : Set (A'.Regular I'))
        χ (mapsTo_punctured χ iχ _ _ h) =
      HA.pairMap ℤ K.1ᶜ K'.1ᶜ χ
          (mapsTo_regMap χ K K' hK) ≫
        HA.pairMap ℤ K'.1ᶜ ({z'}ᶜ : Set (A'.Regular I')) (ContinuousMap.id _)
          (GA.mapsTo_compl_singleton z' hz') := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact pairMap_eq (R := ℤ) _ _ (ContinuousMap.ext fun _ => rfl) _ _
  exact pushed_heq (R := ℤ) _ _ _ _ sq3 hn c.chain cc.chain hcc
variable (p : ChartPair A I A' I')

def imageK (K : KSet (A.Regular I)) : KSet (A'.Regular I') :=
  ⟨p.e '' K.1, K.2.image p.e.continuous⟩

theorem image_mem {K : KSet (A.Regular I)} {z : A.Regular I} {w : A'.Regular I'}
    (e : p.e z = w) (hz : z ∈ K.1) : w ∈ (imageK p K).1 :=
  ⟨z, hz, e⟩

theorem image_int (hp : p.Open) (K : KSet (A.Regular I)) {z : A.Regular I} {w : A'.Regular I'}
    (e : p.e z = w) (hz : z ∈ interior K.1) : w ∈ interior (imageK p K).1 :=
  interior_maximal (Set.image_mono interior_subset) (hp.1.isOpenMap _ isOpen_interior)
    ⟨z, hz, e⟩

/-- One pushed cycle works for all represented values, including boundary centres. -/
theorem push (hp : p.Open) (K : KSet (A.Regular I)) (c : GA.ReliefCycle A I ℤ K) :
    ∃ cc : GA.ReliefCycle A' I' ℤ (imageK p K),
      ∀ {z : A.Regular I} {w : A'.Regular I'} {v : GA.chartLine A I z ℤ}
        {u : GA.chartLine A' I' w ℤ} {hz : z ∈ K.1} {hw : w ∈ (imageK p K).1},
        p.At z w v u → c.Represents z hz v → cc.Represents w hw u := by
  obtain ⟨he, hb, hval, hbd, hn⟩ := hp
  have hK : ∀ y, y ∈ K.1 ↔ p.e y ∈ (imageK p K).1 :=
    fun _ => he.injective.mem_set_image.symm
  obtain ⟨cc, hcb, hcc⟩ := push_cycle p.e hbd hn K (imageK p K) hK c
  refine ⟨cc, ?_⟩
  intro z w v u hz hw h hc
  unfold GA.ReliefCycle.Represents at hc ⊢
  by_cases hzbd : z.val ∈ A.charts.bd I
  · obtain ⟨hwbd, hv⟩ := h.2.2 hzbd
    rw [dif_pos hzbd] at hc
    rw [dif_pos hwbd]
    have hw1 : p.b ⟨z, hzbd⟩ = ⟨w, hwbd⟩ := Subtype.ext ((hval ⟨z, hzbd⟩).trans h.1)
    have hm := mapsTo_punctured p.b hb.injective _ _ hw1
    exact isClassOf_push (R := ℤ) (HA.pairMap ℤ _ _ p.b hm) (congrArg (· - 1) hn)
      (push_pointBd p.e p.b hb.injective hval hbd hn K (imageK p K) hK c cc hcb
        z hzbd hz w hwbd hw hw1) (hv hm) hc
  · obtain ⟨hwbd, hv⟩ := h.2.1 hzbd
    rw [dif_neg hzbd] at hc
    rw [dif_neg hwbd]
    have hm := mapsTo_punctured p.e he.injective _ _ h.1
    exact isClassOf_push (R := ℤ) (HA.pairMap ℤ _ _ p.e hm) hn
      (push_point p.e he.injective hn K (imageK p K) hK c cc hcc z hz w hw h.1)
      (hv hm) hc

end Cycles
end ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer
end
