import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Tail

/-!
# Integral germ-level product identity
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique chg_smul)
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

section Germ

variable {XA XB YA YB YT : Type}
  [TopologicalSpace XA] [CompactSpace XA] [T2Space XA]
  [TopologicalSpace XB] [CompactSpace XB] [T2Space XB]
  [TopologicalSpace YA] [CompactSpace YA] [T2Space YA]
  [TopologicalSpace YB] [CompactSpace YB] [T2Space YB]
  [TopologicalSpace YT] [CompactSpace YT] [T2Space YT]
  {ιA ιB κA κB κT : Type}
  [DecidableEq ιA] [Fintype ιA] [DecidableEq ιB] [Fintype ιB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq κT]
  {dA dB dPA dPB dPT : ℤ}
  (A : GA.Atlas XA ιA dA) (B : GA.Atlas XB ιB dB)
  (P : GA.Atlas (XA × XB) (ιA ⊕ ιB) (dA + dB))
  (PA : GA.Atlas YA κA dPA) (PB : GA.Atlas YB κB dPB)
  (PT : GA.Atlas YT κT dPT)

/-- Abstract integral germ-level product identity at the reference point. -/
theorem prod_germ_abs
    (lZ : HA.RelativeShuffleLeibniz ℤ)
    (fA : ιA → κA) (fB : ιB → κB) (fP : ιA ⊕ ιB → κT) (fProd : κA ⊕ κB → κT)
    (hfP : ∀ s, fP s = fProd (Sum.map fA fB s))
    (chartP : ∀ I J, P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (hcP : IsProductCharts A B P chartP)
    (r1 : Function.Injective fProd)
    (r2 : ∀ a, labelAt PT.lab (fProd (Sum.inl a)) = labelAt PA.lab a)
    (r3 : ∀ b, labelAt PT.lab (fProd (Sum.inr b)) = labelAt PB.lab b)
    (IA : Finset ιA) (IB : Finset ιB)
    (mA : A.charts.space IA ≃ₜ PA.charts.space (IA.image fA))
    (mB : B.charts.space IB ≃ₜ PB.charts.space (IB.image fB))
    (mP : P.charts.space (productIndex IA IB) ≃ₜ PT.charts.space ((productIndex IA IB).image fP))
    (mProd : PA.charts.space (IA.image fA) × PB.charts.space (IB.image fB) ≃ₜ
      PT.charts.space (((IA.image fA).disjSum (IB.image fB)).image fProd))
    (hregP : ∀ z, z ∈ P.charts.reg (productIndex IA IB) ↔
      mP z ∈ PT.charts.reg ((productIndex IA IB).image fP))
    (rreg : ∀ y, y.1 ∈ PA.charts.reg (IA.image fA) ∧ y.2 ∈ PB.charts.reg (IB.image fB) ↔
      mProd y ∈ PT.charts.reg (((IA.image fA).disjSum (IB.image fB)).image fProd))
    (hpm : ∀ z : P.charts.space (productIndex IA IB),
      HEq (mP z) (mProd (mA (chartP IA IB z).1, mB (chartP IA IB z).2)))
    (yA0 : A.Regular IA) (yB0 : B.Regular IB)
    (hyA : yA0.val ∉ A.charts.bd IA) (hyB : yB0.val ∉ B.charts.bd IB)
    (yA' : PA.Regular (IA.image fA)) (hyA' : yA'.val ∉ PA.charts.bd (IA.image fA))
    (yB' : PB.Regular (IB.image fB)) (hyB' : yB'.val ∉ PB.charts.bd (IB.image fB))
    (φA : C(GA.E A.lab IA, GA.E PA.lab (IA.image fA))) (hφA : Set.MapsTo φA {0}ᶜ {0}ᶜ)
    (hdA : GA.dimE A.lab IA = GA.dimE PA.lab (IA.image fA))
    (χA : C(A.Regular IA, PA.Regular (IA.image fA))) (hχA : Set.MapsTo χA {yA0}ᶜ {yA'}ᶜ)
    (wzA : GA.ObsLine A.lab IA ℤ) (czA : GA.chartLine A IA yA0 ℤ)
    (a1 : yA'.val = mA yA0.val) (a2 : ∀ z, (χA z).val = mA z.val)
    (a3 : ∀ v (a : ↥IA), HEq (φA v ⟨fA a.1, Finset.mem_image_of_mem _ a.2⟩) (v a))
    (oA : GA.ObsLine PA.lab (IA.image fA) ℤ → GA.chartLine PA (IA.image fA) yA' ℤ)
    (a4 : HEq (HA.pointMap ℤ yA0 yA' (GA.regDim A IA) χA hχA (intPart yA0 hyA czA))
      (intPart yA' hyA' (oA ((obsLineMap φA hφA hdA).hom wzA))))
    (φB : C(GA.E B.lab IB, GA.E PB.lab (IB.image fB))) (hφB : Set.MapsTo φB {0}ᶜ {0}ᶜ)
    (hdB : GA.dimE B.lab IB = GA.dimE PB.lab (IB.image fB))
    (χB : C(B.Regular IB, PB.Regular (IB.image fB))) (hχB : Set.MapsTo χB {yB0}ᶜ {yB'}ᶜ)
    (wzB : GA.ObsLine B.lab IB ℤ) (czB : GA.chartLine B IB yB0 ℤ)
    (b1 : yB'.val = mB yB0.val) (b2 : ∀ z, (χB z).val = mB z.val)
    (b3 : ∀ v (a : ↥IB), HEq (φB v ⟨fB a.1, Finset.mem_image_of_mem _ a.2⟩) (v a))
    (oB : GA.ObsLine PB.lab (IB.image fB) ℤ → GA.chartLine PB (IB.image fB) yB' ℤ)
    (b4 : HEq (HA.pointMap ℤ yB0 yB' (GA.regDim B IB) χB hχB (intPart yB0 hyB czB))
      (intPart yB' hyB' (oB ((obsLineMap φB hφB hdB).hom wzB))))
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (hy0 : (regProd hcP IA IB (yA0, yB0)).val ∉ P.charts.bd (productIndex IA IB))
    (xP : YT)
    (y0' : PT.Regular ((productIndex IA IB).image fP))
    (hf0' : GA.Foot PT.transitions ∅ ((productIndex IA IB).image fP) y0'.val (PT.base xP))
    (hy0' : y0'.val ∉ PT.charts.bd ((productIndex IA IB).image fP))
    (φP : C(GA.E P.lab (productIndex IA IB), GA.E PT.lab ((productIndex IA IB).image fP)))
    (hφP : Set.MapsTo φP {0}ᶜ {0}ᶜ)
    (hdP : GA.dimE P.lab (productIndex IA IB) = GA.dimE PT.lab ((productIndex IA IB).image fP))
    (χP : C(P.Regular (productIndex IA IB), PT.Regular ((productIndex IA IB).image fP)))
    (hχP : Set.MapsTo χP {regProd hcP IA IB (yA0, yB0)}ᶜ {y0'}ᶜ)
    (czP : GA.chartLine P (productIndex IA IB) (regProd hcP IA IB (yA0, yB0)) ℤ)
    (p1 : y0'.val = mP (regProd hcP IA IB (yA0, yB0)).val)
    (p2 : ∀ z, (χP z).val = mP z.val)
    (p3 : ∀ v (a : ↥(productIndex IA IB)), HEq (φP v ⟨fP a.1, Finset.mem_image_of_mem _ a.2⟩) (v a))
    (hdI : GA.dimE A.lab IA + GA.dimE B.lab IB = GA.dimE P.lab (productIndex IA IB))
    (hnP : GA.regDim A IA + GA.regDim B IB = GA.regDim P (productIndex IA IB))
    (hmI : Set.MapsTo (prodIn A B P Φ IA IB) {(0, 0)}ᶜ {0}ᶜ)
    (hmτ : Set.MapsTo (regProd hcP IA IB) {(yA0, yB0)}ᶜ {regProd hcP IA IB (yA0, yB0)}ᶜ)
    (hK : ((IA.image fA).disjSum (IB.image fB)).image fProd = (productIndex IA IB).image fP)
    (hrA : GA.regDim A IA = GA.regDim PA (IA.image fA))
    (hrB : GA.regDim B IB = GA.regDim PB (IB.image fB))
    (hrPP : GA.regDim P (productIndex IA IB) = GA.regDim PT ((productIndex IA IB).image fP))
    (oP : ∀ (K : Finset κT) (y : PT.Regular K), GA.Foot PT.transitions ∅ K y.val (PT.base xP) →
      GA.ObsLine PT.lab K ℤ → GA.chartLine PT K y ℤ)
    (wzP : GA.ObsLine P.lab (productIndex IA IB) ℤ)
    (hwzP : wzP = HA.pointMap ℤ ((0 : GA.E A.lab IA), (0 : GA.E B.lab IB))
      (0 : GA.E P.lab (productIndex IA IB)) (GA.dimE P.lab (productIndex IA IB))
      (prodIn A B P Φ IA IB) hmI
      (crossN ℤ lZ (0 : GA.E A.lab IA) (0 : GA.E B.lab IB) (GA.dimE A.lab IA)
        (GA.dimE B.lab IB) (GA.dimE P.lab (productIndex IA IB)) hdI wzA wzB))
    (p4 : HEq (HA.pointMap ℤ (regProd hcP IA IB (yA0, yB0)) y0' (GA.regDim P (productIndex IA IB))
        χP hχP (intPart (regProd hcP IA IB (yA0, yB0)) hy0 czP))
      (intPart y0' hy0' (oP _ y0' hf0' ((obsLineMap φP hφP hdP).hom wzP))))
    (sgn : ℤ)
    (hgerm_fn : ∀ (fG : C(PA.Regular (IA.image fA) × PB.Regular (IB.image fB),
        PT.Regular (((IA.image fA).disjSum (IB.image fB)).image fProd)))
      (_hfG : Function.Injective fG)
      (_hfGv : ∀ p, (fG p).val = mProd (p.1.val, p.2.val))
      (hf0 : GA.Foot PT.transitions ∅ (((IA.image fA).disjSum (IB.image fB)).image fProd)
        (fG (yA', yB')).val (PT.base xP))
      (φo : C(GA.E PA.lab (IA.image fA) × GA.E PB.lab (IB.image fB),
        GA.E PT.lab (((IA.image fA).disjSum (IB.image fB)).image fProd)))
      (_hobs : ObsMatchesProd PA.lab PB.lab PT.lab fProd (IA.image fA) (IB.image fB) φo)
      (W : GA.ObsLine PT.lab (((IA.image fA).disjSum (IB.image fB)).image fProd) ℤ),
      PushesTo φo (0, 0) 0
        (HA.pointCrossBilinear ℤ lZ (0 : GA.E PA.lab (IA.image fA)) (0 : GA.E PB.lab (IB.image fB))
          (GA.dimE PA.lab _) (GA.dimE PB.lab _)
          ((obsLineMap φA hφA hdA).hom wzA) ((obsLineMap φB hφB hdB).hom wzB)) W →
      GermProd lZ fG yA' yB' sgn (oA ((obsLineMap φA hφA hdA).hom wzA))
        (oB ((obsLineMap φB hφB hdB).hom wzB)) (oP _ (fG (yA', yB')) hf0 W)) :
    HA.pointMap ℤ (yA0, yB0) (regProd hcP IA IB (yA0, yB0)) (GA.regDim P (productIndex IA IB))
        (regProd hcP IA IB) hmτ (crossN ℤ lZ yA0 yB0 (GA.regDim A IA) (GA.regDim B IB) _ hnP
          (intPart yA0 hyA czA) (intPart yB0 hyB czB)) =
      sgn • intPart (regProd hcP IA IB (yA0, yB0)) hy0 czP := by
  let y0 := regProd hcP IA IB (yA0, yB0)
  obtain ⟨φo, hφo0, hφod, hφoA, hφoB⟩ :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.exists_obsProd PA.lab PB.lab PT.lab
      fProd r1 r2 r3 (IA.image fA) (IB.image fB)
  let fG : C(PA.Regular (IA.image fA) × PB.Regular (IB.image fB),
      PT.Regular (((IA.image fA).disjSum (IB.image fB)).image fProd)) :=
    ⟨fun p => ⟨mProd (p.1.val, p.2.val), (rreg _).1 ⟨p.1.property, p.2.property⟩⟩, by
      apply Continuous.subtype_mk
      exact mProd.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk
          (continuous_subtype_val.comp continuous_snd))⟩
  have fGinj : Function.Injective fG := by
    intro p q h
    have h' := mProd.injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj h').1) (Subtype.ext (Prod.mk.inj h').2)
  have hχo : Topology.IsOpenEmbedding χP := by
    have e : χP = ⟨subtypeHomeo mP _ _ hregP, (subtypeHomeo _ _ _ _).continuous⟩ :=
      ContinuousMap.ext fun z => Subtype.ext (p2 z)
    rw [e]
    exact (subtypeHomeo _ _ _ _).isOpenEmbedding
  have h0 : χP y0 = y0' := Subtype.ext ((p2 y0).trans p1.symm)
  have hpinj := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ χP hχo y0 y0' h0
    (GA.regDim P (productIndex IA IB)) hχP).1
  have hχreg : ∀ a b, (χP (regProd hcP IA IB (a, b))).val = mP (regProd hcP IA IB (a, b)).val :=
    fun a b => p2 _
  have hχG : ∀ a b, HEq (χP (regProd hcP IA IB (a, b))).val (fG (χA a, χB b)).val := by
    intro a b
    refine (heq_of_eq (hχreg a b)).trans ((hpm _).trans (heq_of_eq ?_))
    have e : chartP IA IB (regProd hcP IA IB (a, b)).val = (a.val, b.val) :=
      (chartP IA IB).apply_symm_apply _
    rw [e]
    change _ = mProd ((χA a).val, (χB b).val)
    rw [a2, b2]
  have hy0G : HEq y0'.val (fG (yA', yB')).val := by
    have h1 : χA yA0 = yA' := Subtype.ext ((a2 yA0).trans a1.symm)
    have h2 : χB yB0 = yB' := Subtype.ext ((b2 yB0).trans b1.symm)
    have h3 := hχG yA0 yB0
    rw [h1, h2] at h3
    exact (heq_of_eq (congrArg Subtype.val h0).symm).trans h3
  have p3' : ∀ v (a : ↥(productIndex IA IB))
      (b : ↥((productIndex IA IB).image fP)),
      b.1 = fP a.1 → HEq (φP v b) (v a) := by
    intro v a b hb
    obtain rfl : b = ⟨fP a.1, Finset.mem_image_of_mem _ a.2⟩ := Subtype.ext hb
    exact p3 v a
  clear p1 p2 p3 hχreg hχo h0
  generalize (productIndex IA IB).image fP = K at hK y0' hf0' hy0' φP hφP hdP χP hχP p4 p3' hχG hy0G hpinj hrPP
  subst hK
  have hy0e : y0' = fG (yA', yB') := Subtype.ext (eq_of_heq hy0G)
  subst hy0e
  have hχe : ∀ a b, χP (regProd hcP IA IB (a, b)) = fG (χA a, χB b) := fun a b =>
    Subtype.ext (eq_of_heq (hχG a b))
  have hdK : GA.dimE PA.lab (IA.image fA) + GA.dimE PB.lab (IB.image fB) =
      GA.dimE PT.lab (((IA.image fA).disjSum (IB.image fB)).image fProd) := hφod.symm
  have hφoinj : Set.MapsTo (⟨φo, φo.continuous⟩ : C(_, _)) {(0, 0)}ᶜ {0}ᶜ :=
    fun p hp h => hp (φo.injective (h.trans hφo0.symm))
  let W : GA.ObsLine PT.lab (((IA.image fA).disjSum (IB.image fB)).image fProd) ℤ :=
    HA.pointMap ℤ (0, 0) 0 _ ⟨φo, φo.continuous⟩ hφoinj
      (crossN ℤ lZ (0 : GA.E PA.lab (IA.image fA)) (0 : GA.E PB.lab (IB.image fB)) _ _ _ hdK
        ((obsLineMap φA hφA hdA).hom wzA) ((obsLineMap φB hφB hdB).hom wzB))
  have hW : HEq ((obsLineMap φP hφP hdP).hom wzP) W := by
    rw [hwzP]
    refine (obsLineMap_heq φP hφP hdP _).trans ?_
    have hcomp := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp ℤ
      ((0 : GA.E A.lab IA), (0 : GA.E B.lab IB)) (0 : GA.E P.lab (productIndex IA IB))
      (0 : GA.E PT.lab _) (GA.dimE P.lab (productIndex IA IB)) (prodIn A B P Φ IA IB) φP
      hmI hφP
    refine (heq_of_eq (hcomp _).symm).trans ?_
    refine cross_obs_heq ℤ lZ (0 : GA.E A.lab IA) (0 : GA.E B.lab IB)
      (0 : GA.E PA.lab _) (0 : GA.E PB.lab _) (0 : GA.E PT.lab _) φA φB hφA hφB
      ⟨φo, φo.continuous⟩ (φP.comp (prodIn A B P Φ IA IB)) ?_ hφo0 (hφP.comp hmI) hφoinj
      _ _ _ _ _ _ hdA hdB hdP hdI hdK
      wzA wzB _ _ (obsLineMap_heq φA hφA hdA wzA) (obsLineMap_heq φB hφB hdB wzB)
    intro a b
    change φP (prodIn A B P Φ IA IB (a, b)) = φo (φA a, φB b)
    funext s
    apply eq_of_heq
    obtain ⟨s, hs⟩ := s
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    rcases Finset.mem_disjSum.1 hs' with ⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩
    · obtain ⟨α', hα', rfl⟩ := Finset.mem_image.1 hα
      have hm : Sum.inl α' ∈ productIndex IA IB := by simpa [productIndex] using hα'
      refine (p3' _ ⟨Sum.inl α', hm⟩ _ (by rw [hfP]; rfl)).trans
        ((prodIn_inl A B P Φ hΦ IA IB a b α' hα' hm).trans ?_)
      exact ((hφoA (φA a, φB b) ⟨_, hα⟩ ⟨_, hs⟩ rfl).trans (a3 a ⟨α', hα'⟩)).symm
    · obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 hβ
      have hm : Sum.inr β' ∈ productIndex IA IB := by simpa [productIndex] using hβ'
      refine (p3' _ ⟨Sum.inr β', hm⟩ _ (by rw [hfP]; rfl)).trans
        ((prodIn_inr A B P Φ hΦ IA IB a b β' hβ' hm).trans ?_)
      exact ((hφoB (φA a, φB b) ⟨_, hβ⟩ ⟨_, hs⟩ rfl).trans (b3 b ⟨β', hβ'⟩)).symm
  have hobs : ObsMatchesProd PA.lab PB.lab PT.lab fProd (IA.image fA) (IB.image fB)
      ⟨φo, φo.continuous⟩ :=
    ⟨φo.injective, hφo0, fun p a => hφoA p a ⟨_, _⟩ rfl, fun p b => hφoB p b ⟨_, _⟩ rfl⟩
  have hpush : PushesTo (⟨φo, φo.continuous⟩ : C(_, _)) (0, 0) 0
      (HA.pointCrossBilinear ℤ lZ (0 : GA.E PA.lab (IA.image fA)) (0 : GA.E PB.lab (IB.image fB))
        (GA.dimE PA.lab _) (GA.dimE PB.lab _)
        ((obsLineMap φA hφA hdA).hom wzA) ((obsLineMap φB hφB hdB).hom wzB)) W := by
    intro hm
    have key : ∀ (n : ℕ) (hn : GA.dimE PA.lab (IA.image fA) + GA.dimE PB.lab (IB.image fB) = n)
        (a : HA.pointH ℤ (0 : GA.E PA.lab (IA.image fA)) _)
        (b : HA.pointH ℤ (0 : GA.E PB.lab (IB.image fB)) _),
        HEq (HA.pointMap ℤ (0, 0) (0 : GA.E PT.lab (((IA.image fA).disjSum (IB.image fB)).image fProd)) _
            ⟨φo, φo.continuous⟩ hm (HA.pointCrossBilinear ℤ lZ 0 0 _ _ a b))
          (HA.pointMap ℤ (0, 0) 0 n ⟨φo, φo.continuous⟩ hφoinj
            (crossN ℤ lZ 0 0 _ _ n hn a b)) := by
      intro n hn a b
      subst hn
      rfl
    exact key _ hdK _ _
  have hgerm := hgerm_fn fG fGinj (fun _ => rfl) hf0' ⟨φo, φo.continuous⟩ hobs W hpush
  have hG := germProd_apply lZ fG yA' yB' _ _ _ _ hgerm hyA' hyB' hy0'
  apply hpinj
  rw [map_zsmul]
  apply eq_of_heq
  have hcomp := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp ℤ (yA0, yB0) y0
    (fG (yA', yB')) (GA.regDim P (productIndex IA IB)) (regProd hcP IA IB) χP hmτ hχP
  refine (heq_of_eq (hcomp _).symm).trans ?_
  have hfGm : Set.MapsTo fG {(yA', yB')}ᶜ {fG (yA', yB')}ᶜ := fun p hp h => hp (fGinj h)
  refine (cross_obs_heq ℤ lZ yA0 yB0 yA' yB' (fG (yA', yB')) χA χB hχA hχB fG
    (χP.comp (regProd hcP IA IB)) (fun a b => hχe a b) rfl (hχP.comp hmτ) hfGm _ _ _ _ _ _
    hrA hrB (hnP.symm.trans (by rw [hrA, hrB])) hnP rfl _ _ _ _ a4.symm b4.symm).trans ?_
  have e1 : crossN ℤ lZ yA' yB' (GA.regDim PA (IA.image fA)) (GA.regDim PB (IB.image fB)) _ rfl
        (intPart yA' hyA' (oA ((obsLineMap φA hφA hdA).hom wzA)))
        (intPart yB' hyB' (oB ((obsLineMap φB hφB hdB).hom wzB))) =
      HA.pointCrossBilinear ℤ lZ yA' yB' _ _
        (intPart yA' hyA' (oA ((obsLineMap φA hφA hdA).hom wzA)))
        (intPart yB' hyB' (oB ((obsLineMap φB hφB hdB).hom wzB))) := rfl
  refine (heq_of_eq (congrArg (HA.pointMap ℤ (yA', yB') (fG (yA', yB')) _ fG hfGm) e1)).trans ?_
  refine (hG hfGm).trans ?_
  have hcongr : ∀ (n m : ℕ) (h : n = m) (s : ℤ) (a : HA.pointH ℤ (fG (yA', yB')) n)
      (b : HA.pointH ℤ (fG (yA', yB')) m), HEq a b → HEq (s • b) (s • a) := by
    intro n m h s a b hab
    subst h
    rw [eq_of_heq hab]
  rw [eq_of_heq hW] at p4
  exact hcongr _ _ hrPP _ _ _ p4

end Germ

section Main

variable (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B) (sA : c.F.X.Strata A)
  (sB : c.F.X.Strata B)

local notation "AA" => closedA (GeomContext.data c) A (le_refl sA)
local notation "BB" => closedA (GeomContext.data c) B (le_refl sB)
local notation "pin" => ResolutionPinning.ProdData.input (GeomContext.prods c d)
local notation "PP" => ProductInput.atlas pin (le_refl sA) (le_refl sB)
local notation "Tx" => ProductInput.exterior pin (le_refl sA) (le_refl sB)
local notation "hPP" => ProductInput.units pin (le_refl sA) (le_refl sB)
local notation "pa" => VA.StratifiedAtlas.atlas (CornerAtlas.atlas
  (EquivariantCornerAtlas.toCornerAtlas (GeomContext.Atl c)) A sA)
local notation "pb" => VA.StratifiedAtlas.atlas (CornerAtlas.atlas
  (EquivariantCornerAtlas.toCornerAtlas (GeomContext.Atl c)) B sB)
local notation "pt" => VA.StratifiedAtlas.atlas (CornerAtlas.atlas
  (EquivariantCornerAtlas.toCornerAtlas (GeomContext.Atl c)) T (prodStratum _ d sA sB))

/-- The integral chain-level product identity at the reference point. -/
theorem prod_germ_int
    (lZ : HA.RelativeShuffleLeibniz ℤ)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (vA : ↥((c.ω.O A sA).fiber xA.val)) (vB : ↥((c.ω.O B sB).fiber xB.val))
    (vP : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber (prodBase c d sA sB (xA, xB))))
    (hprod : IsProdValue c d sA sB xA.val xB.val (prodBase c d sA sB (xA, xB)) vA vB vP)
    (IA : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index A sA))
    (IB : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index B sB))
    (yA0 : (AA).Regular IA) (yB0 : (BB).Regular IB)
    (hyA : yA0.val ∉ (AA).charts.bd IA) (hyB : yB0.val ∉ (BB).charts.bd IB)
    (yA' : (pa).Regular (IA.image (Resolution.incIdx c.e A sA)))
    (hfA' : GA.Foot (pa).transitions ∅ (IA.image (Resolution.incIdx c.e A sA))
      yA'.val ((pa).base (fullHomeo c A sA xA)))
    (hyA' : yA'.val ∉ (pa).charts.bd (IA.image (Resolution.incIdx c.e A sA)))
    (yB' : (pb).Regular (IB.image (Resolution.incIdx c.e B sB)))
    (hfB' : GA.Foot (pb).transitions ∅ (IB.image (Resolution.incIdx c.e B sB))
      yB'.val ((pb).base (fullHomeo c B sB xB)))
    (hyB' : yB'.val ∉ (pb).charts.bd (IB.image (Resolution.incIdx c.e B sB)))
    (φA : C(GA.E (AA).lab IA, GA.E (pa).lab (IA.image (Resolution.incIdx c.e A sA))))
    (hφA : Set.MapsTo φA {0}ᶜ {0}ᶜ)
    (hdA : GA.dimE (AA).lab IA = GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)))
    (χA : C((AA).Regular IA, (pa).Regular (IA.image (Resolution.incIdx c.e A sA))))
    (hχA : Set.MapsTo χA {yA0}ᶜ {yA'}ᶜ)
    (wzA : GA.ObsLine (AA).lab IA ℤ) (czA : GA.chartLine AA IA yA0 ℤ)
    (a1 : yA'.val = stratumRef c A sA IA yA0.val)
    (a2 : ∀ z, (χA z).val = stratumRef c A sA IA z.val)
    (a3 : ∀ v (a : ↥IA), HEq (φA v ⟨Resolution.incIdx c.e A sA a.1,
      Finset.mem_image_of_mem _ a.2⟩) (v a))
    (a4 : HEq (HA.pointMap ℤ yA0 yA' (GA.regDim AA IA) χA hχA (intPart yA0 hyA czA))
      (intPart yA' hyA' (c.ω.isOrientation A sA (IA.image (Resolution.incIdx c.e A sA))
        (fullHomeo c A sA xA) yA' hfA' vA ((obsLineMap φA hφA hdA).hom wzA))))
    (φB : C(GA.E (BB).lab IB, GA.E (pb).lab (IB.image (Resolution.incIdx c.e B sB))))
    (hφB : Set.MapsTo φB {0}ᶜ {0}ᶜ)
    (hdB : GA.dimE (BB).lab IB = GA.dimE (pb).lab (IB.image (Resolution.incIdx c.e B sB)))
    (χB : C((BB).Regular IB, (pb).Regular (IB.image (Resolution.incIdx c.e B sB))))
    (hχB : Set.MapsTo χB {yB0}ᶜ {yB'}ᶜ)
    (wzB : GA.ObsLine (BB).lab IB ℤ) (czB : GA.chartLine BB IB yB0 ℤ)
    (b1 : yB'.val = stratumRef c B sB IB yB0.val)
    (b2 : ∀ z, (χB z).val = stratumRef c B sB IB z.val)
    (b3 : ∀ v (a : ↥IB), HEq (φB v ⟨Resolution.incIdx c.e B sB a.1,
      Finset.mem_image_of_mem _ a.2⟩) (v a))
    (b4 : HEq (HA.pointMap ℤ yB0 yB' (GA.regDim BB IB) χB hχB (intPart yB0 hyB czB))
      (intPart yB' hyB' (c.ω.isOrientation B sB (IB.image (Resolution.incIdx c.e B sB))
        (fullHomeo c B sB xB) yB' hfB' vB ((obsLineMap φB hφB hdB).hom wzB))))
    (Φ : (GA.E (AA).lab Finset.univ × GA.E (BB).lab Finset.univ) ≃L[ℝ] GA.E (PP).lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (hy0 : (regProd (Tx).isProduct IA IB (yA0, yB0)).val ∉ (PP).charts.bd (productIndex IA IB))
    (y0' : (pt).Regular ((productIndex IA IB).image (prodF c d sA sB)))
    (hf0' : GA.Foot (pt).transitions ∅ ((productIndex IA IB).image (prodF c d sA sB))
      y0'.val ((pt).base (prodHomeo c d sA sB (xA, xB))))
    (hy0' : y0'.val ∉ (pt).charts.bd ((productIndex IA IB).image (prodF c d sA sB)))
    (φP : C(GA.E (PP).lab (productIndex IA IB),
      GA.E (pt).lab ((productIndex IA IB).image (prodF c d sA sB))))
    (hφP : Set.MapsTo φP {0}ᶜ {0}ᶜ)
    (hdP : GA.dimE (PP).lab (productIndex IA IB) =
      GA.dimE (pt).lab ((productIndex IA IB).image (prodF c d sA sB)))
    (χP : C((PP).Regular (productIndex IA IB),
      (pt).Regular ((productIndex IA IB).image (prodF c d sA sB))))
    (hχP : Set.MapsTo χP {regProd (Tx).isProduct IA IB (yA0, yB0)}ᶜ {y0'}ᶜ)
    (czP : GA.chartLine PP (productIndex IA IB) (regProd (Tx).isProduct IA IB (yA0, yB0)) ℤ)
    (p1 : y0'.val = prodM c d sA sB (productIndex IA IB)
      (regProd (Tx).isProduct IA IB (yA0, yB0)).val)
    (p2 : ∀ z, (χP z).val = prodM c d sA sB (productIndex IA IB) z.val)
    (p3 : ∀ v (a : ↥(productIndex IA IB)), HEq (φP v ⟨prodF c d sA sB a.1,
      Finset.mem_image_of_mem _ a.2⟩) (v a))
    (hdI : GA.dimE (AA).lab IA + GA.dimE (BB).lab IB = GA.dimE (PP).lab (productIndex IA IB))
    (hnP : GA.regDim AA IA + GA.regDim BB IB = GA.regDim PP (productIndex IA IB))
    (hmI : Set.MapsTo (prodIn AA BB PP Φ IA IB) {(0, 0)}ᶜ {0}ᶜ)
    (hmτ : Set.MapsTo (regProd (Tx).isProduct IA IB) {(yA0, yB0)}ᶜ
      {regProd (Tx).isProduct IA IB (yA0, yB0)}ᶜ)
    (hK : ((IA.image (Resolution.incIdx c.e A sA)).disjSum
        (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB) =
      (productIndex IA IB).image (prodF c d sA sB))
    (p4 : HEq (HA.pointMap ℤ (regProd (Tx).isProduct IA IB (yA0, yB0)) y0'
        (GA.regDim PP (productIndex IA IB)) χP hχP
        (intPart (regProd (Tx).isProduct IA IB (yA0, yB0)) hy0 czP))
      (intPart y0' hy0' (c.ω.isOrientation T (prodStratum c.F.X d sA sB)
        ((productIndex IA IB).image (prodF c d sA sB))
        (prodHomeo c d sA sB (xA, xB)) y0' hf0' vP
        ((obsLineMap φP hφP hdP).hom
          (HA.pointMap ℤ ((0 : GA.E (AA).lab IA), (0 : GA.E (BB).lab IB))
            (0 : GA.E (PP).lab (productIndex IA IB)) (GA.dimE (PP).lab (productIndex IA IB))
            (prodIn AA BB PP Φ IA IB) hmI
            (crossN ℤ lZ
              (0 : GA.E (AA).lab IA) (0 : GA.E (BB).lab IB) (GA.dimE (AA).lab IA)
              (GA.dimE (BB).lab IB) (GA.dimE (PP).lab (productIndex IA IB)) hdI wzA wzB)))))) :
    let y0 := regProd (Tx).isProduct IA IB (yA0, yB0)
    HA.pointMap ℤ (yA0, yB0) y0 (GA.regDim PP (productIndex IA IB)) (regProd (Tx).isProduct IA IB)
        hmτ (crossN ℤ lZ yA0 yB0 (GA.regDim AA IA) (GA.regDim BB IB) _ hnP
          (intPart yA0 hyA czA) (intPart yB0 hyB czB)) =
      paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
          cornerDim c.F.toFlowCategoryDiagram B sB) • intPart y0 hy0 czP := by
  intro y0
  have hrP := prodM_isRestriction c d sA sB
  obtain ⟨_, _, _, _, _, hregP, _⟩ := id hrP
  obtain ⟨r1, r2, r3, _, _, _, _, rreg, _, _⟩ :=
    c.Atl.identification.prod_isRestrictionOfProd d sA sB
  have hpm : ∀ z : (PP).charts.space (productIndex IA IB),
      HEq (prodM c d sA sB (productIndex IA IB) z)
        (c.Atl.identification.prod d sA sB (IA.image (Resolution.incIdx c.e A sA))
          (IB.image (Resolution.incIdx c.e B sB))
          (stratumRef c A sA IA ((Tx).chart IA IB z).1,
            stratumRef c B sB IB ((Tx).chart IA IB z).2)) := fun z =>
    prodRef_heq (prodF_eq c d sA sB) (Tx).chart (stratumRef c A sA) (stratumRef c B sB)
      (c.Atl.identification.prod d sA sB) IA IB (productIndex IA IB) rfl z z HEq.rfl
  exact prod_germ_abs AA BB PP pa pb pt lZ
    (Resolution.incIdx c.e A sA) (Resolution.incIdx c.e B sB) (prodF c d sA sB)
    (prodIdx c.Atl.index d sA sB) (prodF_eq c d sA sB) (Tx).chart (Tx).isProduct
    r1 r2 r3 IA IB (stratumRef c A sA IA) (stratumRef c B sB IB)
    (prodM c d sA sB (productIndex IA IB))
    (c.Atl.identification.prod d sA sB (IA.image (Resolution.incIdx c.e A sA))
      (IB.image (Resolution.incIdx c.e B sB)))
    (hregP (productIndex IA IB)) (rreg _ _) hpm yA0 yB0 hyA hyB yA' hyA' yB' hyB'
    φA hφA hdA χA hχA wzA czA a1 a2 a3
    (fun w => c.ω.isOrientation A sA (IA.image (Resolution.incIdx c.e A sA))
      (fullHomeo c A sA xA) yA' hfA' vA w) a4
    φB hφB hdB χB hχB wzB czB b1 b2 b3
    (fun w => c.ω.isOrientation B sB (IB.image (Resolution.incIdx c.e B sB))
      (fullHomeo c B sB xB) yB' hfB' vB w) b4
    Φ hΦ hy0 (prodHomeo c d sA sB (xA, xB)) y0' hf0' hy0' φP hφP hdP χP hχP czP p1 p2 p3
    hdI hnP hmI hmτ hK
    (regDim_ref AA pa (Resolution.incIdx c.e A sA) (fullHomeo c A sA) (stratumRef c A sA)
      (stratumRef_isRestriction c A sA) (hdimF c A sA) IA)
    (regDim_ref BB pb (Resolution.incIdx c.e B sB) (fullHomeo c B sB) (stratumRef c B sB)
      (stratumRef_isRestriction c B sB) (hdimF c B sB) IB)
    (regDim_ref PP pt (prodF c d sA sB) (prodHomeo c d sA sB) (prodM c d sA sB) hrP
      (hdimP c d sA sB) (productIndex IA IB))
    (fun K y hf w => c.ω.isOrientation T (prodStratum c.F.X d sA sB) K
      (prodHomeo c d sA sB (xA, xB)) y hf vP w)
    _ rfl p4 _
    (fun fG fGinj hfGv hf0 φo hobs W hpush =>
      hprod lZ _ _ yA' yB' hfA' hfB' fG fGinj hfGv hf0 φo hobs _ _ W hpush)

end Main

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product
