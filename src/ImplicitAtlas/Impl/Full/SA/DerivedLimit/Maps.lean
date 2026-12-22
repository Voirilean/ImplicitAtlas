import ImplicitAtlas.Specs.Full.SA.ChainProductTotal

/-! Pardon, Definition A.9.5 and (A.9.6)–(A.9.7).
A single construction allows a change of both the indices and the coefficients.
Weakly increasing chains can be postcomposed even when positions coalesce. -/

noncomputable section
namespace ImplicitAtlas.Full.SA
open CategoryTheory
variable {R I J K : Type} [CommRing R] [Preorder I] [Preorder J] [Preorder K]

namespace InverseComplex

/-- Restrict an inverse diagram along a monotone map. -/
def reindex (F : InverseComplex R I) (u : J →o I) : InverseComplex R J where
  obj a := F.obj (u a)
  step h := F.step (u.mono h)
  step_id _ := F.step_id _
  step_comp h g := F.step_comp (u.mono h) (u.mono g)

variable (F : InverseComplex R I) (u : J →o I) {G : InverseComplex R J}
  (a : Hom (F.reindex u) G)

/-- Evaluate at the image chain, then apply the component at its first vertex. -/
def along (q : ℕ) (i : ℤ) : F.Column q i →ₗ[R] G.Column q i where
  toFun x σ := (a.app (σ 0)).f i (x (u.comp σ))
  map_add' x y := by funext σ; exact map_add _ _ _
  map_smul' c x := by funext σ; simp only [RingHom.id_apply, Pi.smul_apply, map_smul]

theorem along_horizontal (q : ℕ) (i : ℤ) (x : F.Column q i) :
    F.along u a (q+1) i (F.horizontal q i x) =
      G.horizontal q i (F.along u a q i x) := by
  funext σ
  simp only [along, horizontal, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := first_le_face σ k
  let y : ((F.reindex u).obj (faceChain σ k 0)).X i := x (u.comp (faceChain σ k))
  have e := congrArg (fun b => b.f i) (a.comm h)
  exact congrArg (fun z => (-1 : R)^k.val • z)
    (congrArg (fun m => m y) e)

theorem along_hStep (q : ℕ) {i j : ℤ} (h : i = j) (x : F.Column q i) :
    F.along u a (q+1) j (F.hStep q h x) = G.hStep q h (F.along u a q i x) := by
  subst j
  exact F.along_horizontal u a q i x

theorem along_vertical (q : ℕ) (i j : ℤ) (x : F.Column q i) :
    F.along u a q j (F.vertical q i j x) =
      G.vertical q i j (F.along u a q i x) := by
  funext σ
  simp only [along, vertical, LinearMap.coe_mk, AddHom.coe_mk, map_smul]
  exact congrArg (fun z => (-1 : R)^q • z)
    (congrArg (fun m => m (x (u.comp σ))) ((a.app (σ 0)).comm i j).symm)

def alongTotal (n : ℤ) : F.Total n →ₗ[R] G.Total n where
  toFun x q := F.along u a q (n-q) (x q)
  map_add' x y := by funext q; exact map_add (F.along u a q (n-q)) (x q) (y q)
  map_smul' c x := by funext q; exact map_smul (F.along u a q (n-q)) c (x q)

theorem alongTotal_d (n : ℤ) (x : F.Total n) :
    F.alongTotal u a (n+1) (F.totalD n x) = G.totalD n (F.alongTotal u a n x) := by
  funext q
  simp only [alongTotal, LinearMap.coe_mk, AddHom.coe_mk, totalD,
    LinearMap.add_apply, Pi.add_apply, map_add, internal_apply, along_vertical]
  cases q with
  | zero => rw [nerve_zero, nerve_zero, map_zero]
  | succ q => rw [nerve_succ, nerve_succ, along_hStep]

/-- The map on the product totalization. No cofinality hypothesis is needed here. -/
def alongMap : derivedLimit F ⟶ derivedLimit G where
  f n := ModuleCat.ofHom (F.alongTotal u a n)
  comm' i j h := by
    change i + 1 = j at h
    subst j
    rw [derivedLimit_d, derivedLimit_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (F.alongTotal_d u a i x).symm)

end InverseComplex
end ImplicitAtlas.Full.SA
end
