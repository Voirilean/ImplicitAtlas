import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchHomotopyPushParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Basic

/-!
# Detection of Steenrod homology classes by nerve cocycles

Proves `SteenrodNerveDetectionStatement` (Pardon, arXiv:1309.2370v6, Def. A.9.9, Lemma A.9.12):
for every topological space `X` and `d : ℕ`, a cycle `y` in degree `-d` of
`derivedLimit (nerveSystem ℚ X)` represents the zero homology class if every nerve cocycle
`c : NerveGroup ℚ P d →ₗ[ℚ] ℚ` (with `c ∘ₗ nerveBoundary ℚ P d = 0`) annihilates its
constant-chain coordinate `evalCoord P d`.

The proof combines:
1. Linear duality over `ℚ`: a nerve chain killed by every nerve cocycle lies in the image of
   `nerveBoundary ℚ P d`.
2. Vanishing of higher limits for finite-dimensional inverse systems over a directed index
   preorder (`FiniteCW.total_inj`), applied to the directed system `Pieces X` and the
   finite-dimensional nerve complexes `nerveSystem ℚ X`.
-/

open CategoryTheory
open ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushDetect

private theorem pieces_finset_upper_bound (X : Type) [TopologicalSpace X]
    (s : Finset (Pieces X)) : ∃ u : Pieces X, ∀ P ∈ s, P ≤ u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨indiscretePieces X, fun _ h => (Finset.not_mem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨m₁, hm₁⟩ := ih
    refine ⟨a.commonRefinement m₁, fun P hP => ?_⟩
    rcases Finset.mem_insert.mp hP with rfl | hPs
    · exact Pieces.le_commonRefinement_left P m₁
    · exact (hm₁ P hPs).trans (Pieces.le_commonRefinement_right a m₁)

private theorem mem_range_of_killed_by_cocycles {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (v : W)
    (h : ∀ c : W →ₗ[ℚ] ℚ, c.comp f = 0 → c v = 0) :
    v ∈ LinearMap.range f := by
  set B : Submodule ℚ W := LinearMap.range f
  rw [← Submodule.Quotient.mk_eq_zero B]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (B.mkQ v)).mp fun φ => ?_
  have hcomp : (φ.comp B.mkQ).comp f = 0 := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have hmem : f u ∈ B := LinearMap.mem_range_self f u
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero B).mpr hmem, map_zero]
  exact h (φ.comp B.mkQ) hcomp

theorem proved : SteenrodNerveDetectionStatement := by
  intro X _ d y hy
  set F : InverseComplex ℚ (Pieces X) := nerveSystem ℚ X
  set m : ℤ := -(d : ℤ) - 1
  have hm' : -(d : ℤ) = m + 1 := by omega
  have hdir : ∀ s : Finset (Pieces X), ∃ u : Pieces X, ∀ P ∈ s, P ≤ u :=
    pieces_finset_upper_bound X
  -- Unpack the cycle `y` in degree `-(d : ℤ)` and transport to degree `m + 1`.
  set x : (derivedLimit F).X (-(d : ℤ)) := ((derivedLimit F).iCycles (-(d : ℤ))).hom y
  have hx_d : ((derivedLimit F).d (-(d : ℤ)) (-(d : ℤ) + 1)).hom x = 0 := by
    have hcomp : (derivedLimit F).iCycles (-(d : ℤ)) ≫
        (derivedLimit F).d (-(d : ℤ)) (-(d : ℤ) + 1) = 0 :=
      (derivedLimit F).iCycles_d (-(d : ℤ)) (-(d : ℤ) + 1)
    simpa only [x, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using congrArg (fun f => f.hom y) hcomp
  -- Transport `x` along `hm' : -(d : ℤ) = m + 1` so `total_inj` applies directly.
  set x' : F.Total (m + 1) := ((derivedLimit F).XIsoOfEq hm').hom.hom x
  have hx'_tot : F.totalD (m + 1) x' = 0 := by
    have hcomm : ((derivedLimit F).XIsoOfEq hm').hom ≫ (derivedLimit F).d (m + 1) (m + 1 + 1) =
        (derivedLimit F).d (-(d : ℤ)) (-(d : ℤ) + 1) ≫
          ((derivedLimit F).XIsoOfEq (congrArg (· + 1) hm')).hom := by
      have hsub : ∀ (k : ℤ) (hk : -(d : ℤ) = k),
          ((derivedLimit F).XIsoOfEq hk).hom ≫ (derivedLimit F).d k (k + 1) =
            (derivedLimit F).d (-(d : ℤ)) (-(d : ℤ) + 1) ≫
              ((derivedLimit F).XIsoOfEq (congrArg (· + 1) hk)).hom := by
        rintro k rfl
        simp
      exact hsub (m + 1) hm'
    have h0 : ((derivedLimit F).d (m + 1) (m + 1 + 1)).hom x' = 0 := by
      have h2 := congrArg (fun f => f.hom x) hcomm
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      rw [h2, hx_d, map_zero]
    rw [derivedLimit_d] at h0
    exact h0
  -- For each partition `P`, `evalCoord P d x` is a nerve boundary.
  have heval_bdry : ∀ P : Pieces X, evalCoord P d x ∈ LinearMap.range (nerveBoundary ℚ P d) :=
    fun P => mem_range_of_killed_by_cocycles (nerveBoundary ℚ P d) (evalCoord P d x) (hy P)
  -- Convert this to a preimage under `(F.obj P).d` in column `0` at degree `m + 1`.
  have he0 : m + 1 - ((0 : ℕ) : ℤ) = -(d : ℤ) := by push_cast; omega
  have he1 : m - ((0 : ℕ) : ℤ) = -((d + 1 : ℕ) : ℤ) := by push_cast; omega
  have hco_eval : ∀ P : Pieces X,
      co P d (m + 1 - ((0 : ℕ) : ℤ)) he0 (x' 0 (cst P)) = evalCoord P d x := by
    intro P
    have hco_iso : ∀ (e : ℤ) (he : e = -(d : ℤ)) (v : (nerveComplex ℚ P).X e),
        co P d e he v = nerveCoordinates ℚ P d (((nerveComplex ℚ P).XIsoOfEq he).hom.hom v) := by
      rintro e rfl v
      simp [co]
    have hsubst : ∀ (k : ℤ) (hk : -(d : ℤ) = k) (hk0 : k - ((0 : ℕ) : ℤ) = -(d : ℤ)),
        co P d (k - ((0 : ℕ) : ℤ)) hk0 (((derivedLimit F).XIsoOfEq hk).hom.hom x 0 (cst P)) =
          evalCoord P d x := by
      rintro k rfl hk0
      simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, ModuleCat.hom_id,
        LinearMap.id_apply]
      rw [hco_iso]
      rfl
    exact hsubst (m + 1) hm' he0
  have hx0 : ∀ P : Pieces X, ∃ u : (F.obj P).X (m - ((0 : ℕ) : ℤ)),
      (F.obj P).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u = x' 0 (cst P) := by
    intro P
    obtain ⟨a, ha⟩ := heval_bdry P
    refine ⟨(co P (d + 1) _ he1).symm a, (co P d _ he0).injective ?_⟩
    have e1 := co_d P d _ _ he0 he1 ((co P (d + 1) _ he1).symm a)
    rw [LinearEquiv.apply_symm_apply, ha] at e1
    exact e1.trans (hco_eval P).symm
  have hx0' : ∀ τ : Fin 1 →o Pieces X, ∃ u : (F.obj (τ 0)).X (m - ((0 : ℕ) : ℤ)),
      (F.obj (τ 0)).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u = x' 0 τ := by
    have key : ∀ (P : Pieces X) (τ : Fin 1 →o Pieces X), τ = cst P →
        ∃ u : (F.obj (τ 0)).X (m - ((0 : ℕ) : ℤ)),
          (F.obj (τ 0)).d (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) u = x' 0 τ := by
      rintro P τ rfl
      exact hx0 P
    exact fun τ => key (τ 0) τ (eq_cst τ)
  choose b hb using hx0'
  have hb' : F.vertical 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) b = x' 0 := by
    funext τ
    change (-1 : ℚ) ^ 0 • (F.obj (τ 0)).d _ _ (b τ) = x' 0 τ
    rw [pow_zero, one_smul, hb]
  -- Apply vanishing of higher limits (`FiniteCW.total_inj`) to obtain a bounding chain `w`.
  obtain ⟨w, hw⟩ := total_inj F hdir m x' hx'_tot b hb'
  have hdw : ((derivedLimit F).d m (-(d : ℤ))).hom w = x := by
    have h1 : ((derivedLimit F).d m (m + 1)).hom w = x' := by
      rw [derivedLimit_d]
      exact hw
    have h2 : (derivedLimit F).d m (-(d : ℤ)) =
        (derivedLimit F).d m (m + 1) ≫ ((derivedLimit F).XIsoOfEq hm').inv := by
      have hsub : ∀ (k : ℤ) (hk : -(d : ℤ) = k),
          (derivedLimit F).d m (-(d : ℤ)) =
            (derivedLimit F).d m k ≫ ((derivedLimit F).XIsoOfEq hk).inv := by
        rintro k rfl
        simp
      exact hsub (m + 1) hm'
    have h3 := congrArg (fun f => f.hom w) h2
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    rw [h3, h1]
    have h4 := congrArg (fun f => f.hom x) ((derivedLimit F).XIsoOfEq hm').hom_inv_id
    simpa only [x', ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h4
  -- Conclude that the homology class of `y` is zero.
  have hto : ((derivedLimit F).toCycles m (-(d : ℤ))).hom w = y := by
    have hmono : Mono ((derivedLimit F).iCycles (-(d : ℤ))) := inferInstance
    have hinj : Function.Injective ((derivedLimit F).iCycles (-(d : ℤ))).hom :=
      (ModuleCat.mono_iff_injective _).mp hmono
    apply hinj
    have hcomp : (derivedLimit F).toCycles m (-(d : ℤ)) ≫
        (derivedLimit F).iCycles (-(d : ℤ)) = (derivedLimit F).d m (-(d : ℤ)) :=
      (derivedLimit F).toCycles_i m (-(d : ℤ))
    have h3 := (congrArg (fun f => f.hom w) hcomp).trans hdw
    simpa only [x, ModuleCat.hom_comp, LinearMap.comp_apply] using h3
  rw [← hto]
  have hzero : (derivedLimit F).toCycles m (-(d : ℤ)) ≫
      (derivedLimit F).homologyπ (-(d : ℤ)) = 0 :=
    (derivedLimit F).toCycles_comp_homologyπ m (-(d : ℤ))
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using congrArg (fun f => f.hom w) hzero

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.PushDetect
end
