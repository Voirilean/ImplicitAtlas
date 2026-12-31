import ImplicitAtlas.Specs.Full.EQ.OpenOrientationPieces
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Lines
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
Pardon, arXiv:1309.2370v6, Definitions 4.1.1–3 and (A.6.7). Orientation lines of an open
restriction of an atlas. The chart maps are open embeddings, so the comparison of point
homology groups is excision. The computations follow TransportSheaf.Lines.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom)
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
  (label_transport pointMap_square ptEq ptEq_heq mapsTo_homeo)
open ImplicitAtlas.Full.HA.Impl.LocalCross (mapsTo_punctured pointMap_bijective)

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! ### Generic open embeddings -/

section Generic

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

theorem isOpenEmbedding_sub (e : Y → Z) (he : IsOpenEmbedding e) {p : Y → Prop} {q : Z → Prop}
    (hpq : ∀ y, p y ↔ q (e y)) (f : {y // p y} → {z // q z}) (hf : ∀ y, (f y).val = e y.val) :
    IsOpenEmbedding f := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · refine continuous_induced_rng.2 ?_
    exact (he.continuous.comp continuous_subtype_val).congr fun y => (hf y).symm
  · intro a b h
    refine Subtype.ext (he.injective ?_)
    rw [← hf a, ← hf b, h]
  · intro U hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    refine isOpen_induced_iff.2 ⟨e '' W, he.isOpenMap W hW, ?_⟩
    ext z
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hp : p w := (hpq w).2 (hwz ▸ z.2)
      exact ⟨⟨w, hp⟩, hw, Subtype.ext ((hf _).trans hwz)⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.val, hy, (hf y).symm⟩

variable {R : Type} [CommRing R]

/-- An open embedding identifies point homology. -/
def embEq [T2Space Z] (f : C(Y, Z)) (hf : IsOpenEmbedding f) (y : Y) (z : Z) (hz : f y = z)
    {n m : ℕ} (hnm : n = m) : HA.pointH R y n ≃ₗ[R] HA.pointH R z m := by
  subst hnm
  exact LinearEquiv.ofBijective (HA.pointMap R y z n f (mapsTo_punctured f hf.injective y z hz))
    (pointMap_bijective (R := R) f hf y z hz n (mapsTo_punctured f hf.injective y z hz))

theorem embEq_heq [T2Space Z] (f : C(Y, Z)) (hf : IsOpenEmbedding f) (y : Y) (z : Z)
    (hz : f y = z) {n m : ℕ} (hnm : n = m) (a : HA.pointH R y n)
    (hm : Set.MapsTo f {y}ᶜ {z}ᶜ) :
    HEq (embEq (R := R) f hf y z hz hnm a) (HA.pointMap R y z n f hm a) := by
  subst hnm
  rfl

end Generic

/-! ### The restriction -/

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X₀]
  [CompactSpace X₀] [T2Space X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
  {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀} {r : ι₀ ≃ ι} {j : X₀ → X}
  {V : ∀ I, Set (M.charts.space I)} (H : GA.OpenRestriction M r N.toPre j V)

omit [CompactSpace X] [T2Space X] [CompactSpace X₀] [T2Space X₀] in
theorem memI (I : Finset ι₀) : ∀ a, a ∈ I ↔ r a ∈ I.image r :=
  fun _ => (r.injective.mem_finset_image).symm

/-! #### Labels -/

def gam (a : ι₀) : N.lab.Γ a ≃* M.lab.Γ (r a) :=
  Classical.choose (label_transport (FA.labelAt N.lab a) (FA.labelAt M.lab (r a))
    (H.label a).symm)

def eps (a : ι₀) : N.lab.E a ≃L[ℝ] M.lab.E (r a) :=
  Classical.choose (Classical.choose_spec
    (label_transport (FA.labelAt N.lab a) (FA.labelAt M.lab (r a)) (H.label a).symm))

theorem gam_heq (a : ι₀) (c : N.lab.Γ a) : HEq (gam H a c) c :=
  (Classical.choose_spec (Classical.choose_spec
    (label_transport (FA.labelAt N.lab a) (FA.labelAt M.lab (r a)) (H.label a).symm))).1 c

theorem eps_heq (a : ι₀) (v : N.lab.E a) : HEq (eps H a v) v :=
  (Classical.choose_spec (Classical.choose_spec
    (label_transport (FA.labelAt N.lab a) (FA.labelAt M.lab (r a)) (H.label a).symm))).2.1 v

theorem eps_rho (a : ι₀) (c : N.lab.Γ a) (v : N.lab.E a) :
    eps H a (N.lab.ρ a c v) = M.lab.ρ (r a) (gam H a c) (eps H a v) :=
  (Classical.choose_spec (Classical.choose_spec
    (label_transport (FA.labelAt N.lab a) (FA.labelAt M.lab (r a)) (H.label a).symm))).2.2 c v

/-! #### Index sets -/

variable {S : Finset ι₀} {T : Finset ι} (hST : ∀ a, a ∈ S ↔ r a ∈ T)

def idx : ↥S ≃ ↥T := Equiv.subtypeEquiv r hST

def phi : GA.E N.lab S ≃ₜ GA.E M.lab T :=
  (Homeomorph.piCongrRight fun a : S => (eps H a.1).toHomeomorph).trans
    (Homeomorph.piCongrLeft (Y := fun b : T => M.lab.E b.1) (idx hST))

theorem phi_apply (w : GA.E N.lab S) (a : S) : phi H hST w (idx hST a) = eps H a.1 (w a) :=
  Equiv.piCongrLeft_apply_apply (fun b : T => M.lab.E b.1) (idx hST)
    (fun a : S => eps H a.1 (w a)) a

theorem phi_zero : phi H hST 0 = 0 := by
  funext b
  obtain ⟨a, rfl⟩ := (idx hST).surjective b
  rw [phi_apply]
  exact map_zero (eps H a.1)

theorem phi_heq (w : GA.E N.lab S) (a : S) :
    HEq (phi H hST w ⟨r a.1, (hST _).1 a.2⟩) (w a) :=
  (heq_of_eq (phi_apply H hST w a)).trans (eps_heq H a.1 (w a))

def gph (c : GA.Gamma N.lab S) : GA.Gamma M.lab T :=
  Equiv.piCongrLeft (fun b : T => M.lab.Γ b.1) (idx hST) (fun a => gam H a.1 (c a))

theorem gph_apply (c : GA.Gamma N.lab S) (a : S) : gph H hST c (idx hST a) = gam H a.1 (c a) :=
  Equiv.piCongrLeft_apply_apply (fun b : T => M.lab.Γ b.1) (idx hST)
    (fun a : S => gam H a.1 (c a)) a

theorem gph_heq (c : GA.Gamma N.lab S) (a : S) :
    HEq (gph H hST c ⟨r a.1, (hST _).1 a.2⟩) (c a) :=
  (heq_of_eq (gph_apply H hST c a)).trans (gam_heq H a.1 (c a))

theorem phi_rho (c : GA.Gamma N.lab S) (w : GA.E N.lab S) :
    phi H hST (GA.rhoI N.lab S c w) = GA.rhoI M.lab T (gph H hST c) (phi H hST w) := by
  funext b
  obtain ⟨a, rfl⟩ := (idx hST).surjective b
  rw [phi_apply, GA.rhoI_apply, GA.rhoI_apply]
  unfold GA.obsAction
  rw [gph_apply, phi_apply]
  exact eps_rho H a.1 (c a) (w a)

include H hST in
theorem dim_eq : GA.dimE N.lab S = GA.dimE M.lab T := by
  unfold GA.dimE
  exact Finset.sum_equiv r hST fun a _ => (eps H a).toLinearEquiv.finrank_eq

/-! #### Regular loci -/

def chi (I : Finset ι₀) : C(N.Regular I, M.Regular (I.image r)) :=
  ⟨fun y => ⟨H.e I y.val, (H.reg I y.val).1 y.2⟩,
    ((H.openEmbedding I).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem chi_val (I : Finset ι₀) (y : N.Regular I) : (chi H I y).val = H.e I y.val := rfl

theorem chi_open (I : Finset ι₀) : IsOpenEmbedding (chi H I) :=
  isOpenEmbedding_sub (H.e I) (H.openEmbedding I) (fun y => H.reg I y) _ (fun _ => rfl)

theorem chi_bd (I : Finset ι₀) (y : N.Regular I) :
    y.val ∈ N.charts.bd I ↔ (chi H I y).val ∈ M.charts.bd (I.image r) := H.bd I y.val

def beta (I : Finset ι₀) : C(GA.BoundaryRegular N I, GA.BoundaryRegular M (I.image r)) :=
  ⟨fun y => ⟨chi H I y.val, (chi_bd H I y.val).1 y.2⟩,
    ((chi H I).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem beta_val (I : Finset ι₀) (z : GA.BoundaryRegular N I) :
    (beta H I z).val = chi H I z.val := rfl

theorem beta_open (I : Finset ι₀) : IsOpenEmbedding (beta H I) :=
  isOpenEmbedding_sub (chi H I) (chi_open H I) (fun y => chi_bd H I y) _ (fun _ => rfl)

include H in
theorem regDim_img (hd : d₀ = d) (I : Finset ι₀) :
    GA.regDim N I = GA.regDim M (I.image r) := by
  have h1 := dim_eq H (memI (r := r) I)
  unfold GA.regDim
  rw [← h1]
  exact congrArg (fun k : ℤ => (k + (GA.dimE N.lab I : ℤ)).toNat) hd

theorem chi_act (I : Finset ι₀) (c : GA.Gamma N.lab I) (y : N.Regular I) :
    chi H I (N.regularAct I c y) =
      M.regularAct (I.image r) (gph H (memI I) c) (chi H I y) :=
  Subtype.ext (H.act I c _ (fun a => gph_heq H (memI I) c a) y.val)

/-! #### Orientation lines -/

variable {R : Type} [CommRing R]

def obsEq : GA.ObsLine N.lab S R ≃ₗ[R] GA.ObsLine M.lab T R :=
  ptEq (R := R) (phi H hST) (0 : GA.E N.lab S) (0 : GA.E M.lab T) (phi_zero H hST) (dim_eq H hST)

theorem obsEq_heq (w : GA.ObsLine N.lab S R) :
    HEq (obsEq H hST w) (HA.pointMap R (0 : GA.E N.lab S) (0 : GA.E M.lab T)
      (GA.dimE N.lab S) ⟨phi H hST, (phi H hST).continuous⟩
      (mapsTo_homeo _ _ _ (phi_zero H hST)) w) :=
  ptEq_heq _ _ _ _ _ _

theorem obsEq_action (c : GA.Gamma N.lab S) (w : GA.ObsLine N.lab S R) :
    obsEq H hST ((GA.obsLineAction N.lab S c).hom w) =
      (GA.obsLineAction M.lab T (gph H hST c)).hom (obsEq H hST w) := by
  apply eq_of_heq
  refine (obsEq_heq H hST _).trans ?_
  change HEq (HA.pointMap R (0 : GA.E N.lab S) (0 : GA.E M.lab T) (GA.dimE N.lab S)
      ⟨phi H hST, (phi H hST).continuous⟩ (mapsTo_homeo _ _ _ (phi_zero H hST))
      (HA.pointMap R (0 : GA.E N.lab S) (0 : GA.E N.lab S) (GA.dimE N.lab S)
        (GA.rhoMap N.lab S c) (GA.rhoMap_mapsTo N.lab S c) w))
    (HA.pointMap R (0 : GA.E M.lab T) (0 : GA.E M.lab T) (GA.dimE M.lab T)
      (GA.rhoMap M.lab T (gph H hST c)) (GA.rhoMap_mapsTo M.lab T _) (obsEq H hST w))
  have h0 : GA.rhoMap N.lab S c (0 : GA.E N.lab S) = 0 := map_zero (GA.rhoI N.lab S c)
  refine pointMap_square (R := R) (0 : GA.E N.lab S) (0 : GA.E N.lab S) (0 : GA.E M.lab T)
    (0 : GA.E M.lab T) (0 : GA.E M.lab T) rfl (GA.dimE N.lab S) (GA.dimE N.lab S)
    (GA.dimE M.lab T) rfl (dim_eq H hST) (GA.rhoMap N.lab S c)
    ⟨phi H hST, (phi H hST).continuous⟩ ⟨phi H hST, (phi H hST).continuous⟩
    (GA.rhoMap M.lab T (gph H hST c))
    (ContinuousMap.ext fun u => phi_rho H hST c u)
    (mapsTo_punctured _ (GA.rhoMap_injective N.lab S c) _ _ h0)
    (mapsTo_homeo _ _ _ (phi_zero H hST)) (mapsTo_homeo _ _ _ (phi_zero H hST))
    (GA.rhoMap_mapsTo M.lab T _) w _ _ HEq.rfl (obsEq_heq H hST w)

variable (hd : d₀ = d)

open Classical in
def chartEq (I : Finset ι₀) (y : N.Regular I) :
    GA.chartLine N I y R ≃ₗ[R] GA.chartLine M (I.image r) (chi H I y) R :=
  if hy : y.val ∈ N.charts.bd I then
    ((eqToIso (GA.chartLine_of_bd N I y hy R)).toLinearEquiv.trans
      (embEq (beta H I) (beta_open H I) (⟨y, hy⟩ : GA.BoundaryRegular N I)
        (⟨chi H I y, (chi_bd H I y).1 hy⟩ : GA.BoundaryRegular M (I.image r)) rfl
        (congrArg (· - 1) (regDim_img H hd I)))).trans
      (eqToIso (GA.chartLine_of_bd M (I.image r) (chi H I y)
        ((chi_bd H I y).1 hy) R)).symm.toLinearEquiv
  else
    ((eqToIso (GA.chartLine_of_not_bd N I y hy R)).toLinearEquiv.trans
      (embEq (chi H I) (chi_open H I) y (chi H I y) rfl (regDim_img H hd I))).trans
      (eqToIso (GA.chartLine_of_not_bd M (I.image r) (chi H I y)
        (mt (chi_bd H I y).2 hy) R)).symm.toLinearEquiv

theorem chartEq_heq_bd (I : Finset ι₀) (y : N.Regular I) (hy : y.val ∈ N.charts.bd I)
    (v : GA.chartLine N I y R) :
    HEq (chartEq H hd I y v)
      (HA.pointMap R (⟨y, hy⟩ : GA.BoundaryRegular N I)
        (⟨chi H I y, (chi_bd H I y).1 hy⟩ : GA.BoundaryRegular M (I.image r))
        (GA.regDim N I - 1) (beta H I) (mapsTo_punctured _ (beta_open H I).injective _ _ rfl)
        ((eqToHom (GA.chartLine_of_bd N I y hy R)).hom v)) := by
  unfold chartEq
  rw [dif_pos hy]
  exact (heq_eqToHom (GA.chartLine_of_bd M (I.image r) (chi H I y)
    ((chi_bd H I y).1 hy) R).symm _).trans (embEq_heq _ _ _ _ _ _ _ _)

theorem chartEq_heq_int (I : Finset ι₀) (y : N.Regular I) (hy : y.val ∉ N.charts.bd I)
    (v : GA.chartLine N I y R) :
    HEq (chartEq H hd I y v)
      (HA.pointMap R y (chi H I y) (GA.regDim N I) (chi H I)
        (mapsTo_punctured _ (chi_open H I).injective _ _ rfl)
        ((eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom v)) := by
  unfold chartEq
  rw [dif_neg hy]
  exact (heq_eqToHom (GA.chartLine_of_not_bd M (I.image r) (chi H I y)
    (mt (chi_bd H I y).2 hy) R).symm _).trans (embEq_heq _ _ _ _ _ _ _ _)

theorem chartEq_transport (I : Finset ι₀) (y : N.Regular I) (c : GA.Gamma N.lab I)
    (v : GA.chartLine N I y R) :
    HEq (chartEq H hd I (N.regularAct I c y) (GA.chartTransport N R I y c v))
      (GA.chartTransport M R (I.image r) (chi H I y) (gph H (memI I) c)
        (chartEq H hd I y v)) := by
  by_cases hy : y.val ∈ N.charts.bd I
  · have hy1 : (N.regularAct I c y).val ∈ N.charts.bd I := N.charts.bd_act I c y.val hy
    have hy2 : (chi H I y).val ∈ M.charts.bd (I.image r) := (chi_bd H I y).1 hy
    have hy3 := M.charts.bd_act (I.image r) (gph H (memI I) c) (chi H I y).val hy2
    rw [GA.chartTransport_of_bd N R I y hy c,
      GA.chartTransport_of_bd M R (I.image r) (chi H I y) hy2]
    refine (chartEq_heq_bd H hd I _ hy1 _).trans ?_
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    rw [show (eqToHom (GA.chartLine_of_bd N I (N.regularAct I c y) hy1 R)).hom
        (((eqToHom (GA.chartLine_of_bd N I (N.regularAct I c y) hy1 R).symm).hom ∘ₗ
          GA.boundaryTransport N R I y hy c ∘ₗ (eqToHom (GA.chartLine_of_bd N I y hy R)).hom) v) =
        GA.boundaryTransport N R I y hy c ((eqToHom (GA.chartLine_of_bd N I y hy R)).hom v)
        from GA.Impl.BoundaryExact.eqToHom_cancel _ _]
    exact pointMap_square (R := R) (⟨y, hy⟩ : GA.BoundaryRegular N I)
      (⟨N.regularAct I c y, hy1⟩ : GA.BoundaryRegular N I)
      (⟨chi H I y, hy2⟩ : GA.BoundaryRegular M (I.image r))
      (beta H I ⟨N.regularAct I c y, hy1⟩)
      (⟨M.regularAct (I.image r) (gph H (memI I) c) (chi H I y), hy3⟩ :
        GA.BoundaryRegular M (I.image r))
      (Subtype.ext (chi_act H I c y)) (GA.regDim N I - 1) (GA.regDim N I - 1)
      (GA.regDim M (I.image r) - 1) rfl (congrArg (· - 1) (regDim_img H hd I))
      (GA.bdCont N I c) (beta H I) (beta H I) (GA.bdCont M (I.image r) (gph H (memI I) c))
      (ContinuousMap.ext fun u => Subtype.ext (chi_act H I c u.val))
      (GA.bdCont_mapsTo_any N I y hy c) (mapsTo_punctured _ (beta_open H I).injective _ _ rfl)
      (mapsTo_punctured _ (beta_open H I).injective _ _ rfl)
      (GA.bdCont_mapsTo_any M (I.image r) (chi H I y) hy2 _)
      ((eqToHom (GA.chartLine_of_bd N I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_bd H hd I y hy v))
  · have hy1 : (N.regularAct I c y).val ∉ N.charts.bd I :=
      (GA.regularAct_mem_bd_iff N I y c).not.mpr hy
    have hy2 : (chi H I y).val ∉ M.charts.bd (I.image r) := mt (chi_bd H I y).2 hy
    rw [GA.chartTransport_of_not_bd N R I y hy c,
      GA.chartTransport_of_not_bd M R (I.image r) (chi H I y) hy2]
    refine (chartEq_heq_int H hd I _ hy1 _).trans ?_
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    rw [show (eqToHom (GA.chartLine_of_not_bd N I (N.regularAct I c y) hy1 R)).hom
        (((eqToHom (GA.chartLine_of_not_bd N I (N.regularAct I c y) hy1 R).symm).hom ∘ₗ
          GA.interiorTransport N R I y c ∘ₗ (eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom) v) =
        GA.interiorTransport N R I y c ((eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom v)
        from GA.Impl.BoundaryExact.eqToHom_cancel _ _]
    exact pointMap_square (R := R) y (N.regularAct I c y) (chi H I y)
      (chi H I (N.regularAct I c y))
      (M.regularAct (I.image r) (gph H (memI I) c) (chi H I y))
      (chi_act H I c y) (GA.regDim N I) (GA.regDim N I) (GA.regDim M (I.image r)) rfl
      (regDim_img H hd I) (GA.regCont N I c) (chi H I) (chi H I)
      (GA.regCont M (I.image r) (gph H (memI I) c))
      (ContinuousMap.ext fun u => chi_act H I c u)
      (GA.regCont_mapsTo_any N I y c) (mapsTo_punctured _ (chi_open H I).injective _ _ rfl)
      (mapsTo_punctured _ (chi_open H I).injective _ _ rfl)
      (GA.regCont_mapsTo_any M (I.image r) (chi H I y) _)
      ((eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_int H hd I y hy v))

theorem chartEq_action (I : Finset ι₀) (y : N.Regular I) (c : GA.Gamma N.lab I)
    (hc : N.charts.act I c y.val = y.val)
    (hc' : M.charts.act (I.image r) (gph H (memI I) c) (chi H I y).val = (chi H I y).val)
    (v : GA.chartLine N I y R) :
    chartEq H hd I y ((GA.chartLineAction N I y c hc).hom v) =
      (GA.chartLineAction M (I.image r) (chi H I y) (gph H (memI I) c) hc').hom
        (chartEq H hd I y v) := by
  apply eq_of_heq
  by_cases hy : y.val ∈ N.charts.bd I
  · have hy2 : (chi H I y).val ∈ M.charts.bd (I.image r) := (chi_bd H I y).1 hy
    refine (chartEq_heq_bd H hd I y hy _).trans ?_
    unfold GA.chartLineAction
    rw [dif_pos hy, dif_pos hy2]
    change HEq _ ((eqToHom (GA.chartLine_of_bd M (I.image r) (chi H I y) hy2 R).symm).hom
      ((GA.boundaryLineAction M (I.image r) (chi H I y) hy2 (gph H (memI I) c) hc').hom
        ((eqToHom (GA.chartLine_of_bd M (I.image r) (chi H I y) hy2 R)).hom
          (chartEq H hd I y v))))
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    change HEq (HA.pointMap R _ _ _ _ _ ((eqToHom (GA.chartLine_of_bd N I y hy R)).hom
      ((eqToHom (GA.chartLine_of_bd N I y hy R).symm).hom
        ((GA.boundaryLineAction N I y hy c hc).hom
          ((eqToHom (GA.chartLine_of_bd N I y hy R)).hom v))))) _
    rw [GA.Impl.BoundaryExact.eqToHom_cancel]
    exact pointMap_square (R := R) (⟨y, hy⟩ : GA.BoundaryRegular N I)
      (⟨y, hy⟩ : GA.BoundaryRegular N I)
      (⟨chi H I y, hy2⟩ : GA.BoundaryRegular M (I.image r))
      (⟨chi H I y, hy2⟩ : GA.BoundaryRegular M (I.image r))
      (⟨chi H I y, hy2⟩ : GA.BoundaryRegular M (I.image r))
      rfl (GA.regDim N I - 1) (GA.regDim N I - 1)
      (GA.regDim M (I.image r) - 1) rfl (congrArg (· - 1) (regDim_img H hd I))
      (GA.bdCont N I c) (beta H I) (beta H I) (GA.bdCont M (I.image r) (gph H (memI I) c))
      (ContinuousMap.ext fun u => Subtype.ext (chi_act H I c u.val))
      (GA.bdCont_mapsTo N I y hy c hc) (mapsTo_punctured _ (beta_open H I).injective _ _ rfl)
      (mapsTo_punctured _ (beta_open H I).injective _ _ rfl)
      (GA.bdCont_mapsTo M (I.image r) (chi H I y) hy2 _ hc')
      ((eqToHom (GA.chartLine_of_bd N I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_bd H hd I y hy v))
  · have hy2 : (chi H I y).val ∉ M.charts.bd (I.image r) := mt (chi_bd H I y).2 hy
    refine (chartEq_heq_int H hd I y hy _).trans ?_
    unfold GA.chartLineAction
    rw [dif_neg hy, dif_neg hy2]
    change HEq _ ((eqToHom (GA.chartLine_of_not_bd M (I.image r) (chi H I y) hy2 R).symm).hom
      ((GA.interiorLineAction M (I.image r) (chi H I y) (gph H (memI I) c) hc').hom
        ((eqToHom (GA.chartLine_of_not_bd M (I.image r) (chi H I y) hy2 R)).hom
          (chartEq H hd I y v))))
    refine HEq.trans ?_ (heq_eqToHom _ _).symm
    change HEq (HA.pointMap R _ _ _ _ _ ((eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom
      ((eqToHom (GA.chartLine_of_not_bd N I y hy R).symm).hom
        ((GA.interiorLineAction N I y c hc).hom
          ((eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom v))))) _
    rw [GA.Impl.BoundaryExact.eqToHom_cancel]
    exact pointMap_square (R := R) y y (chi H I y) (chi H I y) (chi H I y) rfl
      (GA.regDim N I) (GA.regDim N I) (GA.regDim M (I.image r)) rfl (regDim_img H hd I)
      (GA.regCont N I c) (chi H I) (chi H I) (GA.regCont M (I.image r) (gph H (memI I) c))
      (ContinuousMap.ext fun u => chi_act H I c u)
      (GA.regCont_mapsTo N I y c hc) (mapsTo_punctured _ (chi_open H I).injective _ _ rfl)
      (mapsTo_punctured _ (chi_open H I).injective _ _ rfl)
      (GA.regCont_mapsTo M (I.image r) (chi H I y) _ hc')
      ((eqToHom (GA.chartLine_of_not_bd N I y hy R)).hom v) _ _ HEq.rfl
      ((heq_eqToHom _ _).trans (chartEq_heq_int H hd I y hy v))

/-! #### Footprints -/

theorem footPush (I : Finset ι₀) (x : X₀) (y : N.Regular I)
    (hf : GA.Foot N.transitions ∅ I y.val (N.base x)) :
    GA.Foot M.transitions ∅ (I.image r) (chi H I y).val (M.base (j x)) := by
  have key : ∀ {J : Finset ι}, J = ∅ → ∀ (w : M.charts.space (I.image r))
      (u : M.charts.space J) (u' : M.charts.space ∅), HEq u u' →
      GA.Foot M.transitions J (I.image r) w u →
      GA.Foot M.transitions ∅ (I.image r) w u' := by
    intro J hJ w u u' hu hF
    subst hJ
    rw [← eq_of_heq hu]
    exact hF
  exact key (Finset.image_empty r) _ _ _ (H.base x) ((H.foot_iff ∅ I y.val (N.base x)).1 hf)

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification
end
