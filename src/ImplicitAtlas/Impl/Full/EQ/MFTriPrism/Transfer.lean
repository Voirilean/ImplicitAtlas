import ImplicitAtlas.Impl.Full.EQ.MFTriCoherent.Main
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Transport
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.ProdCells

/-!
Transport of the face conditions of a PL manifold with cells along a PL isomorphism of closed
faces.
-/

open Set Filter Topology
open scoped Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFTriPrism

open ImplicitAtlas.Full.EQ.MFTriCoherent (isPLMap_restrict)

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

/-! ### Elementary PL maps -/

lemma isPLMap_post {X : Type*} {a b c : ℕ} {e : X → Euc a} {f : X → Euc b} (hf : IsPLMap e f)
    (L : Euc b →ᵃ[ℝ] Euc c) : IsPLMap e (fun x => L (f x)) := by
  obtain ⟨T, hc, hT⟩ := hf
  refine ⟨T, hc, fun σ hσ => ?_⟩
  obtain ⟨A, hA⟩ := hT σ hσ
  exact ⟨L.comp A, fun x hx => congrArg L (hA x hx)⟩

lemma isPLMap_self {X : Type*} {a : ℕ} {e : X → Euc a} (h : IsCompactPolyhedron (range e)) :
    IsPLMap e e := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.subset, fun _ _ => ⟨AffineMap.id ℝ (Euc a), fun _ _ => rfl⟩⟩

lemma isPLMap_selfOn {X : Type*} {a : ℕ} {e : X → Euc a} {S : Set X}
    (h : IsCompactPolyhedron (e '' S)) :
    IsPLMap (fun x : S => e x.1) (fun x => e x.1) := by
  refine isPLMap_self ?_
  rwa [show range (fun x : S => e x.1) = e '' S from (image_eq_range e S).symm]

/-- The affine map putting a constant in front of a vector. -/
def consAff (a : ℕ) (c : ℝ) : Euc a →ᵃ[ℝ] Euc (a + 1) :=
  (LinearMap.pi (fun k : Fin (a + 1) =>
    Fin.cases (motive := fun _ => Euc a →ₗ[ℝ] ℝ) 0 (fun i => LinearMap.proj i) k)).toAffineMap +
    AffineMap.const ℝ (Euc a) (Fin.cons c (0 : Euc a) : Euc (a + 1))

lemma consAff_apply (a : ℕ) (c : ℝ) (y : Euc a) : consAff a c y = Fin.cons c y := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k <;> simp [consAff]

/-- The linear map forgetting the first coordinate. -/
def tailAff (a : ℕ) : Euc (a + 1) →ᵃ[ℝ] Euc a :=
  (LinearMap.funLeft ℝ ℝ Fin.succ).toAffineMap

lemma tailAff_cons (a : ℕ) (c : ℝ) (y : Euc a) : tailAff a (Fin.cons c y) = y := by
  funext k
  simp [tailAff, LinearMap.funLeft_apply]

lemma isPLMap_cons {X : Type*} {a b : ℕ} {e : X → Euc a} {f : X → Euc b} (hf : IsPLMap e f)
    (c : Euc a →ᵃ[ℝ] ℝ) : IsPLMap e (fun x => (Fin.cons (c (e x)) (f x) : Euc (b + 1))) := by
  obtain ⟨T, hc, hT⟩ := hf
  refine ⟨T, hc, fun σ hσ => ?_⟩
  obtain ⟨A, hA⟩ := hT σ hσ
  refine ⟨(consAff b 0).comp A +
    (LinearMap.single ℝ (fun _ : Fin (b + 1) => ℝ) 0).toAffineMap.comp c, fun x hx => ?_⟩
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [consAff_apply]
  · simp [consAff_apply, hA x hx, Fin.succ_ne_zero]

lemma isCompact_of_poly {a : ℕ} {P : Set (Euc a)} (h : IsCompactPolyhedron P) : IsCompact P := by
  obtain ⟨T, hT⟩ := h
  rw [hT]
  exact T.isCompact_biUnion fun σ _ => σ.finite_toSet.isCompact_convexHull

/-! ### Transport along a PL isomorphism of sets -/

section Sets

variable {a b k : ℕ} {A : Set (Euc a)} {B : Set (Euc b)}
  (E : PLEquiv (Subtype.val : A → Euc a) (Subtype.val : B → Euc b))
include E

lemma ball_transport {C : Set (Euc a)} (hCA : C ⊆ A) (hC : IsPLBall k C) (x : A)
    (hx : C ∈ 𝓝[A] x.1) :
    ∃ D : Set (Euc b), D ⊆ B ∧ D ∈ 𝓝[B] (E.toEquiv x).1 ∧ IsPLBall k D ∧
      ∃ F : PLEquiv (Subtype.val : C → Euc a) (Subtype.val : D → Euc b),
        ∀ c : C, (F.toEquiv c).1 = (E.toEquiv ⟨c.1, hCA c.2⟩).1 := by
  let D : Set (Euc b) := {y | ∃ c : C, (E.toEquiv ⟨c.1, hCA c.2⟩).1 = y}
  have hDB : D ⊆ B := by
    rintro _ ⟨c, rfl⟩
    exact (E.toEquiv _).2
  have hback : ∀ y : D, (E.toEquiv.symm ⟨y.1, hDB y.2⟩).1 ∈ C := by
    rintro ⟨y, c, hc⟩
    have : (⟨y, hDB ⟨c, hc⟩⟩ : B) = E.toEquiv ⟨c.1, hCA c.2⟩ := Subtype.ext hc.symm
    show (E.toEquiv.symm ⟨y, hDB ⟨c, hc⟩⟩).1 ∈ C
    rw [this, Equiv.symm_apply_apply]
    exact c.2
  let F : C ≃ D :=
    { toFun := fun c => ⟨(E.toEquiv ⟨c.1, hCA c.2⟩).1, c, rfl⟩
      invFun := fun y => ⟨(E.toEquiv.symm ⟨y.1, hDB y.2⟩).1, hback y⟩
      left_inv := fun c => by
        apply Subtype.ext
        simp
      right_inv := fun y => by
        apply Subtype.ext
        simp }
  have hF1 : IsPLMap (Subtype.val : C → Euc a) (fun c => (F c).1) :=
    isPLMap_restrict E.pl (fun c : C => (⟨c.1, hCA c.2⟩ : A))
  have hF2 : IsPLMap (Subtype.val : D → Euc b) (fun y => (F.symm y).1) :=
    isPLMap_restrict E.pl_symm (fun y : D => (⟨y.1, hDB y.2⟩ : B))
  have hrange : range (fun c : C => (F c).1) = D := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact (F c).2
    · intro y hy
      exact ⟨F.symm ⟨y, hy⟩, by simp⟩
  have hDpoly : IsCompactPolyhedron D :=
    hrange ▸ MFChainOps.isCompactPolyhedron_range hC.1 hF1
  have hnhd : D ∈ 𝓝[B] (E.toEquiv x).1 := by
    have hA : (Subtype.val ⁻¹' C : Set A) ∈ 𝓝 x := preimage_coe_mem_nhds_subtype.2 hx
    have hcont : Continuous (E.toEquiv.symm : B → A) :=
      continuous_induced_rng.2 (MFChainOps.IsPLMap.continuous_induced E.pl_symm)
    have h1 : (E.toEquiv.symm : B → A) ⁻¹' (Subtype.val ⁻¹' C) ∈ 𝓝 (E.toEquiv x) :=
      hcont.continuousAt.preimage_mem_nhds (by rwa [Equiv.symm_apply_apply])
    refine preimage_coe_mem_nhds_subtype.1 (mem_of_superset h1 fun y hy => ?_)
    refine ⟨⟨(E.toEquiv.symm y).1, hy⟩, ?_⟩
    simp
  refine ⟨D, hDB, hnhd, ⟨hDpoly, ?_⟩, ⟨F, hF1, hF2⟩, fun c => rfl⟩
  obtain ⟨G⟩ := hC.2
  exact ⟨MFChainOps.plTrans (MFChainOps.plSymm ⟨F, hF1, hF2⟩) G⟩

lemma manifold_transport (h : IsPLManifold k A) : IsPLManifold k B := by
  refine ⟨?_, fun y hy => ?_⟩
  · have hrange : range (fun x : A => (E.toEquiv x).1) = B := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact (E.toEquiv x).2
      · intro y hy
        exact ⟨E.toEquiv.symm ⟨y, hy⟩, by simp⟩
    exact hrange ▸ MFChainOps.isCompactPolyhedron_range h.1 E.pl
  · obtain ⟨C, hCA, hCx, hC⟩ := h.2 _ (E.toEquiv.symm ⟨y, hy⟩).2
    obtain ⟨D, hDB, hDn, hD, -⟩ := ball_transport E hCA hC (E.toEquiv.symm ⟨y, hy⟩) hCx
    rw [Equiv.apply_symm_apply] at hDn
    exact ⟨D, hDB, hDn, hD⟩

lemma interior_transport (x : A) (h : IsPLInteriorPoint k A x.1) :
    IsPLInteriorPoint k B (E.toEquiv x).1 := by
  obtain ⟨C, hCA, hCx, hC, hx, G, hG⟩ := h
  obtain ⟨D, hDB, hDn, hD, F, hF⟩ := ball_transport E hCA hC x hCx
  have hxD : (E.toEquiv x).1 ∈ D := mem_of_mem_nhdsWithin (E.toEquiv x).2 hDn
  refine ⟨D, hDB, hDn, hD, hxD, MFChainOps.plTrans (MFChainOps.plSymm F) G, ?_⟩
  have h1 : F.toEquiv.symm ⟨(E.toEquiv x).1, hxD⟩ = ⟨x.1, hx⟩ := by
    apply F.toEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [hF]
  show ∀ i, 0 < (G.toEquiv (F.toEquiv.symm ⟨(E.toEquiv x).1, hxD⟩)).1 i ∧
    (G.toEquiv (F.toEquiv.symm ⟨(E.toEquiv x).1, hxD⟩)).1 i < 1
  rw [h1]
  exact hG

lemma connected_transport (h : IsConnected A) : IsConnected B := by
  have : ConnectedSpace A := isConnected_iff_connectedSpace.1 h
  have hc : Continuous (fun x : A => (E.toEquiv x).1) :=
    MFChainOps.IsPLMap.continuous_induced E.pl
  have hrange : range (fun x : A => (E.toEquiv x).1) = B := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (E.toEquiv x).2
    · intro y hy
      exact ⟨E.toEquiv.symm ⟨y, hy⟩, by simp⟩
  exact hrange ▸ isConnected_range hc

lemma orientation_transport (h : Nonempty (Orientation A)) : Nonempty (Orientation B) := by
  have key : ∀ {n : ℕ} (P Q : Set (Euc n)), P = Q → Nonempty (Orientation P) →
      Nonempty (Orientation Q) := fun P Q h hp => h ▸ hp
  obtain ⟨o⟩ := key _ _ (MFCylHomotopy.subsetPLCellsData_carrier A).symm h
  exact key _ _ (MFCylHomotopy.subsetPLCellsData_carrier B)
    ⟨MFChainOps.transport (M := MFCylHomotopy.subsetPLCellsData A)
      (M' := MFCylHomotopy.subsetPLCellsData B) E Subtype.val_injective Subtype.val_injective o⟩

end Sets

/-! ### Transport of closed faces -/

/-- A polyhedron mapped bijectively by a PL map is a polyhedron. -/
lemma image_poly {X Y : Type*} {a b : ℕ} {eN : X → Euc a} {eP : Y → Euc b}
    (heN : Function.Injective eN) {S : Set X} {T : Set Y} {f : X → Y}
    (hpoly : IsCompactPolyhedron (eN '' S)) (hf : ∀ x ∈ S, f x ∈ T)
    (hsurj : ∀ y ∈ T, ∃ x ∈ S, f x = y)
    (hpl : IsPLMap (fun x : S => eN x.1) (fun x => eP (f x.1))) :
    IsCompactPolyhedron (eP '' T) := by
  let pS : (eN '' S : Set (Euc a)) → S := fun z => ⟨z.2.choose, z.2.choose_spec.1⟩
  have hpS : ∀ z, eN (pS z).1 = z.1 := fun z => z.2.choose_spec.2
  have h := isPLMap_restrict hpl pS
  rw [show (fun z => eN (pS z).1) = Subtype.val from funext hpS] at h
  have hrange : range (fun z => eP (f (pS z).1)) = eP '' T := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, hf _ (pS z).2, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hsurj y hy
      refine ⟨⟨eN x, x, hx, rfl⟩, ?_⟩
      have : (pS ⟨eN x, x, hx, rfl⟩).1 = x := heN (hpS _)
      show eP (f (pS ⟨eN x, x, hx, rfl⟩).1) = eP (f x)
      rw [this]
  exact hrange ▸ MFChainOps.isCompactPolyhedron_range hpoly h

lemma imageEquiv {X Y : Type*} {a b : ℕ} {eN : X → Euc a} {eP : Y → Euc b}
    (heN : Function.Injective eN) (heP : Function.Injective eP) {S : Set X} {T : Set Y}
    {f : X → Y} {g : Y → X} (hf : ∀ x ∈ S, f x ∈ T) (hg : ∀ y ∈ T, g y ∈ S)
    (hgf : ∀ x ∈ S, g (f x) = x) (hfg : ∀ y ∈ T, f (g y) = y)
    (hplf : IsPLMap (fun x : S => eN x.1) (fun x => eP (f x.1)))
    (hplg : IsPLMap (fun y : T => eP y.1) (fun y => eN (g y.1))) :
    ∃ E : PLEquiv (Subtype.val : (eN '' S : Set (Euc a)) → Euc a)
        (Subtype.val : (eP '' T : Set (Euc b)) → Euc b),
      ∀ (x : X) (hx : x ∈ S), (E.toEquiv ⟨eN x, x, hx, rfl⟩).1 = eP (f x) := by
  let pS : (eN '' S : Set (Euc a)) → S := fun z => ⟨z.2.choose, z.2.choose_spec.1⟩
  have hpS : ∀ z, eN (pS z).1 = z.1 := fun z => z.2.choose_spec.2
  let pT : (eP '' T : Set (Euc b)) → T := fun z => ⟨z.2.choose, z.2.choose_spec.1⟩
  have hpT : ∀ z, eP (pT z).1 = z.1 := fun z => z.2.choose_spec.2
  let E : (eN '' S : Set (Euc a)) ≃ (eP '' T : Set (Euc b)) :=
    { toFun := fun z => ⟨eP (f (pS z).1), _, hf _ (pS z).2, rfl⟩
      invFun := fun z => ⟨eN (g (pT z).1), _, hg _ (pT z).2, rfl⟩
      left_inv := fun z => by
        apply Subtype.ext
        show eN (g (pT ⟨eP (f (pS z).1), _, hf _ (pS z).2, rfl⟩).1) = z.1
        have : (pT ⟨eP (f (pS z).1), _, hf _ (pS z).2, rfl⟩).1 = f (pS z).1 := heP (hpT _)
        rw [this, hgf _ (pS z).2, hpS]
      right_inv := fun z => by
        apply Subtype.ext
        show eP (f (pS ⟨eN (g (pT z).1), _, hg _ (pT z).2, rfl⟩).1) = z.1
        have : (pS ⟨eN (g (pT z).1), _, hg _ (pT z).2, rfl⟩).1 = g (pT z).1 := heN (hpS _)
        rw [this, hfg _ (pT z).2, hpT] }
  have h1 := isPLMap_restrict hplf pS
  rw [show (fun z => eN (pS z).1) = Subtype.val from funext hpS] at h1
  have h2 := isPLMap_restrict hplg pT
  rw [show (fun z => eP (pT z).1) = Subtype.val from funext hpT] at h2
  refine ⟨⟨E, h1, h2⟩, fun x hx => ?_⟩
  have : (pS ⟨eN x, x, hx, rfl⟩).1 = x := heN (hpS _)
  show eP (f (pS ⟨eN x, x, hx, rfl⟩).1) = eP (f x)
  rw [this]

/-- The conditions on a closed face of a PL manifold with cells are inherited by any closed face
PL isomorphic to it by an isomorphism matching the open strata. -/
lemma face_transfer (N P : PLCellsData) (hN : N.IsPLCells) (heP : Function.Injective P.emb)
    (w : N.S) (u : P.S) (hdim : P.dim u = N.dim w)
    (f : N.space → P.space) (g : P.space → N.space)
    (hf : ∀ x ∈ N.closedFace w, f x ∈ P.closedFace u)
    (hg : ∀ y ∈ P.closedFace u, g y ∈ N.closedFace w)
    (hgf : ∀ x ∈ N.closedFace w, g (f x) = x) (hfg : ∀ y ∈ P.closedFace u, f (g y) = y)
    (hplf : IsPLMap (fun x : N.closedFace w => N.emb x.1) (fun x => P.emb (f x.1)))
    (hplg : IsPLMap (fun y : P.closedFace u => P.emb y.1) (fun y => N.emb (g y.1)))
    (hopen : ∀ x ∈ N.closedFace w, (N.strat x = w ↔ P.strat (f x) = u)) :
    IsConnected (P.emb '' P.closedFace u) ∧ Nonempty (Orientation (P.emb '' P.closedFace u)) ∧
      IsPLManifold (P.dim u) (P.emb '' P.closedFace u) ∧
      ∀ y, (y ∈ P.closedFace u ∧
        IsPLInteriorPoint (P.dim u) (P.emb '' P.closedFace u) (P.emb y)) ↔ P.strat y = u := by
  obtain ⟨E, hE⟩ := imageEquiv hN.1 heP hf hg hgf hfg hplf hplg
  obtain ⟨hc, ho, hm, hi⟩ := hN.2.2.2.2 w
  refine ⟨connected_transport E hc, orientation_transport E ho,
    hdim ▸ manifold_transport E hm, fun y => ?_⟩
  rw [hdim]
  have key : ∀ (y : P.space) (hy : y ∈ P.closedFace u),
      E.toEquiv ⟨N.emb (g y), g y, hg y hy, rfl⟩ = ⟨P.emb y, y, hy, rfl⟩ := by
    intro y hy
    apply Subtype.ext
    rw [hE _ (hg y hy), hfg y hy]
  constructor
  · rintro ⟨hy, hint⟩
    have h1 := interior_transport (MFChainOps.plSymm E) ⟨P.emb y, y, hy, rfl⟩ hint
    have h2 : (MFChainOps.plSymm E).toEquiv ⟨P.emb y, y, hy, rfl⟩ =
        ⟨N.emb (g y), g y, hg y hy, rfl⟩ := by
      show E.toEquiv.symm _ = _
      rw [← key y hy, Equiv.symm_apply_apply]
    rw [h2] at h1
    have h3 := (hi (g y)).1 ⟨hg y hy, h1⟩
    have h4 := (hopen _ (hg y hy)).1 h3
    rwa [hfg y hy] at h4
  · intro hs
    have hy : y ∈ P.closedFace u := le_of_eq hs
    have h1 : N.strat (g y) = w := (hopen _ (hg y hy)).2 (by rw [hfg y hy]; exact hs)
    have h2 := ((hi (g y)).2 h1).2
    have h3 := interior_transport E ⟨N.emb (g y), g y, hg y hy, rfl⟩ h2
    rw [key y hy] at h3
    exact ⟨hy, h3⟩

end ImplicitAtlas.Full.EQ.MFTriPrism
