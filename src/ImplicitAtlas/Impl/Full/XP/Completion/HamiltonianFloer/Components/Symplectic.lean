import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Topology

/-!
# Symplectic structure and Hamiltonian restriction to connected components

Restricts `GW.ClosedSymplectic E X` and `Hamiltonian M` to each open connected component
`Piece c`, proving smoothness, closedness, nondegeneracy, and compatibility of the Hamiltonian
vector field.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

section Symplectic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Pullback of the symplectic bilinear form to a connected component. -/
def pieceOmega (M : Full.GW.ClosedSymplectic E X) (c : ConnectedComponents X)
    (p : Piece E c) : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  let dι := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p).toLinearMap
  (M.symp.omega (compIncl E c p)).comp dι dι

theorem pieceOmega_apply (M : Full.GW.ClosedSymplectic E X) (c : ConnectedComponents X)
    (p : Piece E c) (u v : TangentSpace 𝓘(ℝ, E) p) :
    pieceOmega M c p u v =
      M.symp.omega (compIncl E c p)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p v) := rfl

/-- On the component extended-chart target, the coordinate pullback two-form agrees identically
with the ambient coordinate pullback two-form. -/
theorem chartTwoForm_piece_eq (M : Full.GW.ClosedSymplectic E X) (c : ConnectedComponents X)
    (p : Piece E c) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) p).target) (v w : E) :
    Full.AN.chartTwoForm 𝓘(ℝ, E) (Piece E c) (pieceOmega M c) p y v w =
      Full.AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p.val y v w := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let t_p := (extChartAt 𝓘(ℝ, E) p).target
  let t_x := (extChartAt 𝓘(ℝ, E) p.val).target
  let ψ_p := (extChartAt 𝓘(ℝ, E) p).symm
  let ψ_x := (extChartAt 𝓘(ℝ, E) p.val).symm
  have hyx : y ∈ t_x := extChartAt_piece_target_subset c p hy
  have hopen_p : IsOpen t_p := extChartAt_piece_isOpen_target c p
  have hopen_x : IsOpen t_x := extChartAt_ambient_isOpen_target p.val
  have hval : compIncl E c (ψ_p y) = ψ_x y := extChartAt_piece_symm_val c p hy
  have hψp_mdiff : MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_p t_p y :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p).mdifferentiableOn (by simp) y hy
  have hι_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (ψ_p y) :=
    (compIncl_smooth c).mdifferentiableAt (by simp)
  have huniq_p : UniqueMDiffWithinAt 𝓘(ℝ, E) t_p y := hopen_p.uniqueMDiffWithinAt hy
  have hcomp :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (ψ_p y)).comp
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_p t_p y) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c ∘ ψ_p) t_p y := by
    have h1 := mfderivWithin_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y
      (hι_mdiff.mdifferentiableWithinAt (s := Set.univ)) hψp_mdiff (Set.mapsTo_univ _ _) huniq_p
    rw [mfderivWithin_univ] at h1
    exact h1.symm
  have hcongr :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c ∘ ψ_p) t_p y =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x t_p y := by
    refine mfderivWithin_congr huniq_p ?_ hval
    intro z hz
    exact extChartAt_piece_symm_val c p hz
  have hψx_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x y :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) p.val).mdifferentiableOn (by simp) y
      hyx).mdifferentiableAt (hopen_x.mem_nhds hyx)
  have hopen_eq :
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x t_p y =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x t_x y := by
    rw [mfderivWithin_eq_mfderiv huniq_p hψx_mdiff,
      mfderivWithin_eq_mfderiv (hopen_x.uniqueMDiffWithinAt hyx) hψx_mdiff]
  have hderiv :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (ψ_p y)).comp
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_p t_p y) =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x t_x y :=
    hcomp.trans (hcongr.trans hopen_eq)
  change M.symp.omega (compIncl E c (ψ_p y))
      (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (ψ_p y)).comp
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_p t_p y)) v)
      (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (ψ_p y)).comp
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_p t_p y)) w) =
    M.symp.omega (ψ_x y)
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x t_x y v)
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) ψ_x t_x y w)
  rw [hval, hderiv]

/-- Restricted symplectic structure on a connected component. -/
def pieceSymp (M : Full.GW.ClosedSymplectic E X) (c : ConnectedComponents X) :
    Full.AN.SymplecticStructure 𝓘(ℝ, E) (Piece E c) where
  manifold := by
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    infer_instance
  finite := M.symp.finite
  omega := pieceOmega M c
  skew p v w := M.symp.skew (compIncl E c p) _ _
  nondegenerate p := by
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    intro v hv
    have hd := mfderiv_compIncl c p
    apply M.symp.nondegenerate (compIncl E c p) v
    intro w
    have hw := hv w
    rw [pieceOmega_apply, hd] at hw
    exact hw
  smooth p v w := by
    have hsub := extChartAt_piece_target_subset c p
    refine ((M.symp.smooth p.val v w).mono hsub).congr ?_
    intro y hy
    exact chartTwoForm_piece_eq M c p hy v w
  closed p y hy u v w := by
    have hsub := extChartAt_piece_target_subset c p
    have hyx : y ∈ (extChartAt 𝓘(ℝ, E) p.val).target := hsub hy
    have hopen_p : IsOpen (extChartAt 𝓘(ℝ, E) p).target := extChartAt_piece_isOpen_target c p
    have hopen_x : IsOpen (extChartAt 𝓘(ℝ, E) p.val).target :=
      extChartAt_ambient_isOpen_target p.val
    have hfd : ∀ a b : E,
        fderivWithin ℝ (fun z => Full.AN.chartTwoForm 𝓘(ℝ, E) (Piece E c)
          (pieceOmega M c) p z a b) (extChartAt 𝓘(ℝ, E) p).target y =
        fderivWithin ℝ (fun z => Full.AN.chartTwoForm 𝓘(ℝ, E) X
          M.symp.omega p.val z a b) (extChartAt 𝓘(ℝ, E) p.val).target y := by
      intro a b
      rw [fderivWithin_of_isOpen hopen_p hy, fderivWithin_of_isOpen hopen_x hyx]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hopen_p.mem_nhds hy] with z hz
      exact chartTwoForm_piece_eq M c p hz a b
    unfold Full.AN.extDeriv
    rw [hfd v w, hfd w u, hfd u v]
    exact M.symp.closed p.val y hyx u v w

/-- Restricted closed symplectic manifold on a connected component. -/
def pieceClosedSymplectic (M : Full.GW.ClosedSymplectic E X) (c : ConnectedComponents X) :
    Full.GW.ClosedSymplectic E (Piece E c) where
  compact := by
    letI : CompactSpace X := M.compact
    exact piece_compact E c
  hausdorff := by
    letI : T2Space X := M.hausdorff
    infer_instance
  symp := pieceSymp M c

/-- Restricted Hamiltonian on a connected component. -/
def pieceHamiltonian (M : Full.GW.ClosedSymplectic E X) (H : Full.HF.Hamiltonian M)
    (c : ConnectedComponents X) : Full.HF.Hamiltonian (pieceClosedSymplectic M c) where
  value p t := H.value (compIncl E c p) t
  smooth := by
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    exact H.smooth.comp (ContMDiff.prod_map (compIncl_smooth c) contMDiff_id)

theorem pieceHamiltonian_actual (M : Full.GW.ClosedSymplectic E X) (H : Full.HF.Hamiltonian M)
    (c : ConnectedComponents X) (p : Piece E c) (t : Full.AN.FloerTime) :
    (pieceHamiltonian M H c).value p t = H.value (compIncl E c p) t := rfl

/-- The component Hamiltonian vector field pushes forward via `mfderiv (compIncl E c)` to the
ambient Hamiltonian vector field. -/
theorem piece_hamiltonianField_eq (M : Full.GW.ClosedSymplectic E X) (H : Full.HF.Hamiltonian M)
    (c : ConnectedComponents X) (t : Full.AN.FloerTime) (p : Piece E c) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p
      (Full.AN.hamiltonianField (pieceClosedSymplectic M c).symp
        (fun q => (pieceHamiltonian M H c).value q t) p) =
    Full.AN.hamiltonianField M.symp (fun x => H.value x t) (compIncl E c p) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  let dι := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p
  have hd : dι = ContinuousLinearMap.id ℝ E := mfderiv_compIncl c p
  have hH_slice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : X => H.value x t) := by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have hpair : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ (fun x : X => (x, t₀)) :=
      ContMDiff.prod_mk contMDiff_id contMDiff_const
    exact H.smooth.comp hpair
  have hH_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x : X => H.value x t) (compIncl E c p) :=
    hH_slice.mdifferentiableAt (by simp)
  have hι_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p :=
    (compIncl_smooth c).mdifferentiableAt (by simp)
  apply sub_eq_zero.mp
  apply M.symp.nondegenerate (compIncl E c p)
  intro w
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hw : dι w = w := by
    rw [hd]
    rfl
  calc
    M.symp.omega (compIncl E c p)
        (dι (Full.AN.hamiltonianField (pieceClosedSymplectic M c).symp
          (fun q => (pieceHamiltonian M H c).value q t) p)) w
      = M.symp.omega (compIncl E c p)
          (dι (Full.AN.hamiltonianField (pieceClosedSymplectic M c).symp
            (fun q => (pieceHamiltonian M H c).value q t) p)) (dι w) := by rw [hw]
    _ = (pieceClosedSymplectic M c).symp.omega p
          (Full.AN.hamiltonianField (pieceClosedSymplectic M c).symp
            (fun q => (pieceHamiltonian M H c).value q t) p) w := rfl
    _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun q => (pieceHamiltonian M H c).value q t) p w : ℝ) :=
          Full.AN.hamiltonianField_spec (pieceClosedSymplectic M c).symp _ p w
    _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ((fun x => H.value x t) ∘ compIncl E c) p w : ℝ) := rfl
    _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => H.value x t) (compIncl E c p) (dι w) : ℝ) := by
          rw [mfderiv_comp p hH_mdiff hι_mdiff]
          rfl
    _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x => H.value x t) (compIncl E c p) w : ℝ) := by rw [hw]
    _ = M.symp.omega (compIncl E c p)
          (Full.AN.hamiltonianField M.symp (fun x => H.value x t) (compIncl E c p)) w :=
          (Full.AN.hamiltonianField_spec M.symp _ (compIncl E c p) w).symm

end Symplectic

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
end
