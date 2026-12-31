import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFTriRetract.Main
import ImplicitAtlas.Impl.Full.EQ.MFSquareZero.Main
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Orient.Main

/-!
# The standard model computes the saturated model (Pardon §8.7, Lemma 8.7.7, (8.7.2))

For a saturated MF-set `Y` and a valid map `φ` from the standard simplices, the chain map
`mfPush X φ` induces a bijection on homology.  It is injective on chains (it has an explicit left
inverse, because `φ` preserves dimensions), it commutes with the differential (naturality of the
face orientations), and `MFTriRetract.proved` retracts the chains of `Y` onto its image by a map
chain homotopic to the identity.
-/

open Set
set_option maxHeartbeats 4000000

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSimplexHIso

open Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFTriRetract
open ImplicitAtlas.Full.EQ.MFCylHomotopy

variable {I : Type} (Y : MFSet I) (φ : simplexFaceIndex.Hom Y.toFaceIndex) (hφ : φ.Valid)
  {X : Type} [TopologicalSpace X]

/-! ### `mfPush` on generators -/

def pushGen (n : ℕ) (q : MFGen simplexFaceIndex X n) : MFGen Y.toFaceIndex X n :=
  ⟨⟨φ.toFun q.1.1, ⟨⇑q.1.2 ∘ (φ.cellMap q.1.1).symm,
    q.1.2.continuous.comp
      (plHomeo (cellEquiv (Y := stdSimplexMF) φ hφ q.1.1)).symm.continuous⟩⟩,
    (topDim_toFun (Y := stdSimplexMF) φ hφ q.1.1).trans q.2⟩

theorem push_lof (n : ℕ) (q : MFGen simplexFaceIndex X n) (ω : MFOr simplexFaceIndex q.1.1) :
    mfPush X φ n (DirectSum.lof ℤ (MFGen simplexFaceIndex X n)
        (fun q => MFOr simplexFaceIndex q.1.1) q ω) =
      DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1)
        (pushGen Y φ hφ n q) (pushOr (Y := stdSimplexMF) φ hφ q.1.1 ω) := by
  rw [mfPush, DirectSum.toModule_lof]
  have hc : Continuous (⇑q.1.2 ∘ (φ.cellMap q.1.1).symm) ∧
      (Y.toFaceIndex.obj (φ.toFun q.1.1)).topDim = n :=
    ⟨(pushGen Y φ hφ n q).1.2.continuous, (pushGen Y φ hφ n q).2⟩
  unfold mfPushGen
  rw [dif_pos]
  swap
  · exact hc
  change DirectSum.lof ℤ (MFGen Y.toFaceIndex X n) (fun q => MFOr Y.toFaceIndex q.1.1)
    (pushGen Y φ hφ n q) (specLinearMap (IsTransportedOrientation (φ.cellMap q.1.1)) ω) = _
  exact congrArg _ (LinearMap.congr_fun (specLinearMap_cellMap (Y := stdSimplexMF) φ hφ q.1.1) ω)

/-! ### `mfPush` commutes with the differential -/

include hφ in
theorem push_diff (n : ℕ) :
    (mfDiff Y.toFaceIndex X n).comp (mfPush X φ (n+1)) =
      (mfPush X φ n).comp (mfDiff simplexFaceIndex X n) := by
  have hF : FaceOrientationWellPosed := MFWellPosed.proved.1
  refine DirectSum.linearMap_ext ℤ fun q => LinearMap.ext fun ω => ?_
  simp only [LinearMap.comp_apply]
  refine (congrArg (mfDiff Y.toFaceIndex X n) (push_lof Y φ hφ (n+1) q ω)).trans ?_
  refine (mfDiff_lof Y n (pushGen Y φ hφ (n+1) q)
    (pushOr (Y := stdSimplexMF) φ hφ q.1.1 ω)).trans ?_
  refine Eq.trans ?_ (congrArg (mfPush X φ n) (mfDiff_lof stdSimplexMF n q ω)).symm
  rw [map_sum]
  symm
  refine Finset.sum_equiv (φ.stratMap q.1.1).toEquiv
    (fun t => by simp only [Finset.mem_univ]) fun t _ => ?_
  change mfPush X φ n (bd stdSimplexMF n q ω t) =
    bd Y n (pushGen Y φ hφ (n+1) q) (pushOr (Y := stdSimplexMF) φ hφ q.1.1 ω)
      (φ.stratMap q.1.1 t)
  obtain ⟨hchild, hincl, -⟩ := hφ.2 q.1.1 t
  have htop : (Y.toFaceIndex.obj (Y.toFaceIndex.child (φ.toFun q.1.1)
        (φ.stratMap q.1.1 t))).topDim =
      (simplexFaceIndex.obj (simplexFaceIndex.child q.1.1 t)).topDim := by
    rw [hchild]
    exact topDim_toFun (Y := stdSimplexMF) φ hφ (simplexFaceIndex.child q.1.1 t)
  unfold bd
  by_cases hdim : (simplexFaceIndex.obj (simplexFaceIndex.child q.1.1 t)).topDim = n
  swap
  · have hdimY : ¬ (Y.toFaceIndex.obj (Y.toFaceIndex.child (φ.toFun q.1.1)
        (φ.stratMap q.1.1 t))).topDim = n := fun h => hdim (htop.symm.trans h)
    rw [dif_neg, dif_neg, map_zero]
    · exact hdimY
    · exact hdim
  have hdimY : (Y.toFaceIndex.obj (Y.toFaceIndex.child (φ.toFun q.1.1)
      (φ.stratMap q.1.1 t))).topDim = n := htop.trans hdim
  rw [dif_pos, dif_pos]
  swap
  · exact hdimY
  swap
  · exact hdim
  refine (push_lof Y φ hφ n _ _).trans ?_
  let E₀ := plOfEq Y.toFaceIndex
    (cellEquiv (Y := stdSimplexMF) φ hφ (simplexFaceIndex.child q.1.1 t)) hchild
  have hE₀ : ∀ x, φ.cellMap q.1.1 (simplexFaceIndex.incl q.1.1 t x) =
      Y.toFaceIndex.incl (φ.toFun q.1.1) (φ.stratMap q.1.1 t) (E₀.toEquiv x) := by
    intro x
    refine (hincl x).trans (congrArg _ ?_)
    exact (plOfEq_apply Y.toFaceIndex
      (cellEquiv (Y := stdSimplexMF) φ hφ (simplexFaceIndex.child q.1.1 t)) hchild x).symm
  have hdim' : (stdSimplexMF.toFaceIndex.obj
        (stdSimplexMF.toFaceIndex.child q.1.1 t)).topDim + 1 =
      (stdSimplexMF.toFaceIndex.obj q.1.1).topDim :=
    (congrArg (· + 1) hdim).trans q.2.symm
  have hface := LinearMap.congr_fun (faceOr_pushOr (Y := stdSimplexMF) (Y' := Y) hF φ hφ
    q.1.1 t hdim' hchild E₀ hE₀) ω
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hface
  refine Eq.trans ?_ (congrArg _ hface).symm
  symm
  refine lof_transport_plOfEq Y hchild (obj_emb_injective stdSimplexMF _)
    (cellEquiv (Y := stdSimplexMF) φ hφ (simplexFaceIndex.child q.1.1 t)) _ _ ?_ _ _ _
  intro x
  change q.1.2 ((φ.cellMap q.1.1).symm
      (Y.toFaceIndex.incl (φ.toFun q.1.1) (φ.stratMap q.1.1 t) x)) =
    q.1.2 (simplexFaceIndex.incl q.1.1 t ((φ.cellMap (simplexFaceIndex.child q.1.1 t)).symm
      (cast (congrArg Y.toFaceIndex.cell hchild) x)))
  refine congrArg q.1.2 ?_
  rw [Equiv.symm_apply_eq]
  refine ((hincl _).trans (congrArg _ ?_)).symm
  rw [Equiv.apply_symm_apply, cast_cast_self]

/-! ### A left inverse of `mfPush` -/

def invGen (n : ℕ) (k : I) (h : φ.toFun n = k) :
    C(Y.toFaceIndex.cell k, X) → (MFOr Y.toFaceIndex k →ₗ[ℤ] mfChain simplexFaceIndex X n) :=
  h ▸ fun α =>
    (DirectSum.lof ℤ (MFGen simplexFaceIndex X n) (fun q => MFOr simplexFaceIndex q.1.1)
      ⟨⟨n, ⟨⇑α ∘ φ.cellMap n,
        α.continuous.comp
          (plHomeo (cellEquiv (Y := stdSimplexMF) φ hφ n)).continuous⟩⟩,
        MFSimplex.Orient.topDim_simplexCells n⟩) ∘ₗ
    (orLift (transport (plSymm (cellEquiv (Y := stdSimplexMF) φ hφ n))
      (obj_emb_injective Y _) (obj_emb_injective stdSimplexMF n)) (transport_neg _ _ _))

def pushInv (n : ℕ) : mfChain Y.toFaceIndex X n →ₗ[ℤ] mfChain simplexFaceIndex X n :=
  DirectSum.toModule ℤ (MFGen Y.toFaceIndex X n) (mfChain simplexFaceIndex X n)
    (fun q => if h : φ.toFun n = q.1.1 then invGen Y φ hφ n q.1.1 h q.1.2 else 0)

theorem pushInv_push (n : ℕ) (x : mfChain simplexFaceIndex X n) :
    pushInv Y φ hφ n (mfPush X φ n x) = x := by
  have key : (pushInv Y φ hφ n).comp (mfPush X φ n) = LinearMap.id := by
    refine DirectSum.linearMap_ext ℤ fun q => LinearMap.ext fun ω => ?_
    obtain ⟨⟨i, β⟩, hi⟩ := q
    obtain rfl : n = i := hi.symm.trans (MFSimplex.Orient.topDim_simplexCells i)
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    refine (congrArg (pushInv Y φ hφ n) (push_lof Y φ hφ n ⟨⟨n, β⟩, hi⟩ ω)).trans ?_
    rw [pushInv, DirectSum.toModule_lof, dif_pos (show φ.toFun n =
      (pushGen Y φ hφ n ⟨⟨n, β⟩, hi⟩).1.1 from rfl)]
    have hω : (orLift (transport (plSymm (cellEquiv (Y := stdSimplexMF) φ hφ n))
          (obj_emb_injective Y _) (obj_emb_injective stdSimplexMF n))
          (transport_neg _ _ _)).comp (pushOr (Y := stdSimplexMF) φ hφ n) = LinearMap.id := by
      refine orMod_hom_ext _ _ fun o => ?_
      rw [LinearMap.comp_apply, pushOr, orLift_gen, orLift_gen, transport_symm_transport,
        LinearMap.id_apply]
    have hω' := LinearMap.congr_fun hω ω
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hω'
    refine (congrArg (DirectSum.lof ℤ (MFGen simplexFaceIndex X n)
      (fun q => MFOr simplexFaceIndex q.1.1) _) hω').trans ?_
    exact lof_fun_congr simplexFaceIndex n _ β (fun y => by
      change β ((φ.cellMap n).symm (φ.cellMap n y)) = β y
      rw [Equiv.symm_apply_apply]) hi ω
  exact LinearMap.congr_fun key x

include hφ in
theorem push_injective (n : ℕ) : Function.Injective (mfPush X φ n) :=
  Function.LeftInverse.injective (g := pushInv Y φ hφ n) (pushInv_push Y φ hφ n)

/-! ### The theorem -/

theorem proved :
    ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (φ : simplexFaceIndex.Hom Y.toFaceIndex), φ.Valid →
        ∀ (X : Type) [TopologicalSpace X] (n : ℕ),
          ∃ β, IsInducedHomologyMap φ X n β ∧ Function.Bijective β := by
  intro I Y hsat φ hφ X _ n
  obtain ⟨H, R, hR0, hRs, hRrange, hRj⟩ := MFTriRetract.proved Y hsat φ hφ X
  have hsq : ∀ (m : ℕ) (w : mfChain Y.toFaceIndex X (m+2)),
      mfDiff Y.toFaceIndex X m (mfDiff Y.toFaceIndex X (m+1) w) = 0 := fun m w =>
    LinearMap.congr_fun (MFSquare.mfSquareZero Y X m) w
  have hj : ∀ (m : ℕ) (w : mfChain simplexFaceIndex X (m+1)),
      mfDiff Y.toFaceIndex X m (mfPush X φ (m+1) w) =
        mfPush X φ m (mfDiff simplexFaceIndex X m w) := fun m w =>
    LinearMap.congr_fun (push_diff Y φ hφ m) w
  have hc : ∀ z ∈ mfCycles simplexFaceIndex X n,
      mfPush X φ n z ∈ mfCycles Y.toFaceIndex X n := by
    intro z hz
    cases n with
    | zero => exact Submodule.mem_top
    | succ m =>
      refine LinearMap.mem_ker.2 ?_
      have hz0 : mfDiff simplexFaceIndex X m z = 0 := LinearMap.mem_ker.1 hz
      rw [hj, hz0, map_zero]
  have hRz : ∀ z ∈ mfCycles Y.toFaceIndex X n,
      R n z = z + mfDiff Y.toFaceIndex X n (H n z) := by
    intro z hz
    cases n with
    | zero =>
      rw [hR0]
      rfl
    | succ m =>
      have hz0 : mfDiff Y.toFaceIndex X m z = 0 := LinearMap.mem_ker.1 hz
      rw [hRs m]
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, hz0, map_zero,
        add_zero]
  have hRd : ∀ b : mfChain Y.toFaceIndex X (n+1),
      R n (mfDiff Y.toFaceIndex X n b) = mfDiff Y.toFaceIndex X n (R (n+1) b) := by
    intro b
    have h1 : mfDiff Y.toFaceIndex X n (R (n+1) b) = mfDiff Y.toFaceIndex X n b
        + mfDiff Y.toFaceIndex X n (H n (mfDiff Y.toFaceIndex X n b)) := by
      rw [hRs n]
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add, hsq,
        add_zero]
    rw [h1]
    cases n with
    | zero =>
      rw [hR0]
      rfl
    | succ m =>
      rw [hRs m]
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, hsq, map_zero,
        add_zero]
  have hle : (mfBoundaries simplexFaceIndex X n).comap (mfCycles simplexFaceIndex X n).subtype ≤
      Submodule.comap ((mfPush X φ n).restrict hc)
        ((mfBoundaries Y.toFaceIndex X n).comap (mfCycles Y.toFaceIndex X n).subtype) := by
    intro z hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hz)
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2
      (LinearMap.mem_range.2 ⟨mfPush X φ (n+1) w, ?_⟩))
    rw [hj, hw]
    rfl
  refine ⟨Submodule.mapQ _ _ ((mfPush X φ n).restrict hc) hle, ⟨hc, fun z => rfl⟩, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hy' := (Submodule.Quotient.mk_eq_zero _).1 hy
    obtain ⟨b, hb⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hy')
    have hb' : mfDiff Y.toFaceIndex X n b = mfPush X φ n x := hb
    have hfix : R n (mfPush X φ n x) = mfPush X φ n x := LinearMap.congr_fun (hRj n) x
    obtain ⟨w, hw⟩ := hRrange (n+1) (LinearMap.mem_range_self (R (n+1)) b)
    have hxw : mfDiff simplexFaceIndex X n w = x := by
      apply push_injective Y φ hφ n
      rw [← hj, hw, ← hRd, hb', hfix]
    exact (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨w, hxw⟩))
  · intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := hRrange n (LinearMap.mem_range_self (R n) z)
    have hxc : x ∈ mfCycles simplexFaceIndex X n := by
      cases n with
      | zero => exact Submodule.mem_top
      | succ m =>
        refine LinearMap.mem_ker.2 (push_injective Y φ hφ m ?_)
        have hz0 : mfDiff Y.toFaceIndex X m z = 0 := LinearMap.mem_ker.1 hz
        rw [map_zero, ← hj, hx, hRz z hz, map_add, hz0, hsq, add_zero]
    refine ⟨Submodule.Quotient.mk ⟨x, hxc⟩, (Submodule.Quotient.eq _).2 ?_⟩
    refine Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨H n z, ?_⟩)
    change mfDiff Y.toFaceIndex X n (H n z) = mfPush X φ n x - z
    rw [hx, hRz z hz, add_sub_cancel_left]

end ImplicitAtlas.Full.EQ.MFSimplexHIso
