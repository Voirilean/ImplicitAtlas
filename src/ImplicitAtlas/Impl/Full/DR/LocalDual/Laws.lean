import ImplicitAtlas.Specs.Full.DR.LocalDual

/-! Coefficient identities for Pardon A.9.11–12. -/
noncomputable section
open CategoryTheory Opposite
namespace ImplicitAtlas.Full.DR
variable {R X : Type} [CommRing R] [TopologicalSpace X]
variable {F : HA.OnCompacts R X} {S T W : Set X}

theorem finiteLocal.stalk (h : finiteLocal F) (x : X) :
    Module.Finite R (HA.compactStalk F x) ∧ Module.Free R (HA.compactStalk F x) := by
  obtain ⟨U,n,_,hx,e,he⟩ := h x
  let a : Frame F U := ⟨n,e,he⟩
  exact ⟨Module.Finite.equiv (a.fiber x hx).symm, Module.Free.of_equiv (a.fiber x hx).symm⟩

theorem Frame.fiber_section (a : Frame F S) (K : KSet X) (h : K.1 ⊆ S)
    (z : F.obj K) (x : X) (hx : x ∈ K.1) :
    a.fiber x (h hx) (sectionValue F K x hx z) = a.coord K h z ⟨x,hx⟩ :=
  a.natural K (pointK x) (Set.singleton_subset_iff.mpr hx) h z ⟨x,rfl⟩

theorem Frame.change_trans (a : Frame F S) (b : Frame F T) (c : Frame F W)
    (x : X) (hx : x ∈ S) (hy : x ∈ T) (hz : x ∈ W) :
    (a.change b x hx hy).trans (b.change c x hy hz) = a.change c x hx hz := by
  apply LinearEquiv.ext
  intro z
  simp [Frame.change]

theorem Frames.all_at_point {P : SA.Pieces X} (a : Frames F P) (x : X)
    (z : F.obj (pointK x)) : z ∈ a.sections (pointK x) := by
  intro v y w hy hw u k
  have ey : y = x := hy
  have ew : w = x := hw
  subst y w
  rfl

/-- The inclusion on singleton compacta is a linear isomorphism. -/
def Frames.stalkEquiv {P : SA.Pieces X} (a : Frames F P) (x : X) :
    HA.compactStalk a.Fpre x ≃ₗ[R] HA.compactStalk F x where
  toFun z := z.val
  invFun z := ⟨z,a.all_at_point x z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Frames.stalkEquiv_apply {P : SA.Pieces X} (a : Frames F P) (x : X)
    (z : HA.compactStalk a.Fpre x) :
    a.stalkEquiv x z = a.inclusion.app (op (pointK x)) z := rfl

theorem Frames.le_refine {P Q : SA.Pieces X} (a : Frames F P) (h : P ≤ Q)
    (K : KSet X) : a.sections K ≤ (a.refine h).sections K := by
  intro z hz v x y hx hy u w
  have i := closure_mono (SA.Pieces.subset_coarseOf h v)
  exact hz (SA.Pieces.coarseOf h v) x y hx hy (i u) (i w)

theorem dual_evalSquare {A B : ModuleCat.{0} R} (M : ModuleCat.{0} R) (t : A ≃ₗ[R] B) :
    evalSquare M t := by
  intro φ z
  change φ (t.symm (t z)) = φ z
  rw [t.symm_apply_apply]

theorem dualTransport_trans {A B C M : ModuleCat.{0} R} (s : A ≃ₗ[R] B) (t : B ≃ₗ[R] C)
    (φ : A →ₗ[R] M) :
    dualTransport (s.trans t) φ = dualTransport t (dualTransport s φ) := by
  apply LinearMap.ext
  intro z
  rfl

theorem Frame.eval_change (a : Frame F S) (b : Frame F T) (M : ModuleCat.{0} R) :
    a.evalCompat b M := by
  intro x hx hy φ z
  change φ (a.fiber x hx ((b.fiber x hy).symm (b.fiber x hy z))) = φ (a.fiber x hx z)
  rw [LinearEquiv.symm_apply_apply]

end ImplicitAtlas.Full.DR
end
