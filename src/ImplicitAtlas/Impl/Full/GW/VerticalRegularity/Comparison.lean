import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Incidence

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM Filter Topology
set_option maxHeartbeats 1800000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

namespace Vertical
variable {a : ThickenedMap J β α} (S : Slice a)

/-- (B.1.7) chooses the ordered intersections near the fixed enumeration.
We also compare (9.2.3) and (B.1.9) on the whole central fibre. -/
def Slice.Moving {k : ℕ} {p : ℝ} {M : Model a k p} (b : Chart M) : Prop :=
  ∃ y : M.U → ∀ i, Fin (α i).r → a.domain.curve.C,
    (∀ i j, y 0 i j = ((S.enumerate i).symm j).val) ∧
    (∀ i j, ContinuousAt (fun t => y t i j) 0) ∧
    ∀ᶠ t in 𝓝 0, ∀ i,
      Set.range (y t i) = (vary b.toCoordinates t) ⁻¹' (α i).D.carrier ∧
      Function.Injective (y t i) ∧
      let pts := listPoints S.P S.s (fun j => S.iso.hom (y t i j))
      (S.s,pts) ∈ (S.lift i).domain ∧ ∀ z,
        (S.lift i).lift pts (S.P.realise S.s (S.iso.hom z)).val = b.φ t i z

/-- The fixed incidence conditions are on the domain variables only.
The extra equation in (B.1.8) is the projection of e modulo E'. -/
def Slice.RegularWith (E' : Submodule ℝ (Coeff α)) : Prop :=
  ∃ k p, ∃ (M : Model a k p) (b : Chart M), S.Moving b ∧
    Function.Surjective (fun v : {w : M.U × M.E // ∀ i,
      M.ξ w.1 (S.stab.y i) ∈ S.stab.D.tangent (a.u (S.stab.y i))} =>
        (fderiv ℝ b.F b.center v.val, E'.mkQ (M.coeff v.val.2)))

theorem Slice.regular_implies_vertical (E' : Submodule ℝ (Coeff α))
    (hs : S.RegularWith E') (ha : ∀ e ∈ thickAut a, e = Equiv.refl _) :
    Regular a := by
  obtain ⟨k,p,M,b,_,h⟩ := hs
  refine ⟨k,p,M,b,b.criterion.mpr ⟨?_,ha⟩⟩
  intro y
  obtain ⟨v,hv⟩ := h (y,0)
  exact ⟨v.val, congrArg Prod.fst hv⟩

abbrev Slice.Solutions := {t : AN.GWTuple S.input // t.IsModuliPoint S.input}

/-- Compare the actual maps and relabellings, forgetting precisely the ℓ
auxiliary marks. The equality of perturbation coefficients fixes the projection. -/
def Slice.Same (t : S.Solutions) (x : ThickenedMapSpace J β α) : Prop :=
  ∃ r : StableThickened J β α, r.classOf = x ∧
    ∃ e : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := S.stab.ℓ)
      (S.P.obj t.val.base).val),
      S.coeff t.val.param = r.val.param ∧
      (∀ z, t.val.map (S.P.realise t.val.base (e.hom z)) = r.val.u z) ∧
      (∀ i, (t.val.base, fun j => (t.val.pts (S.index ⟨i,j⟩)).val) ∈ (S.lift i).domain) ∧
      (∀ i z, S.lifting (fun j => (t.val.pts j).val) i
        (S.P.realise t.val.base (e.hom z)).val = r.val.φ i z)

theorem Slice.same_coeff {t : S.Solutions} {x : ThickenedMapSpace J β α}
    (h : S.Same t x) : S.coeff t.val.param = sAll x := by
  obtain ⟨r,rfl,_,he,_⟩ := h
  exact he

/-- Neighbourhoods in the graph topology of (B.1.5) and the quotient of 9.2.4. -/
def Slice.Comparison (τ : TopologicalSpace (ThickenedMapSpace J β α))
    (x : ThickenedMapSpace J β α) : Prop :=
  letI := τ
  ∃ h : S.center.IsModuliPoint S.input,
    ∃ U : Set S.Solutions, ∃ V' : Set (ThickenedMapSpace J β α),
      IsOpen U ∧ IsOpen V' ∧ ∃ hc : (⟨S.center,h⟩ : S.Solutions) ∈ U,
      ∃ f : ↥U ≃ₜ ↥V', (f ⟨_,hc⟩).val = x ∧ ∀ z : ↥U, S.Same z.val (f z).val

def localModel (τ : TopologicalSpace (ThickenedMapSpace J β α))
    (E' : Submodule ℝ (Coeff α)) (x : ThickenedMapSpace J β α) : Prop :=
  ∃ a : StableThickened J β α, a.classOf = x ∧
    ∃ S : Slice a.val, S.Assembled ∧ S.RegularWith E' ∧ S.Comparison τ x

variable {Idx : Type} (data : Idx → ThickeningDatum g n atlas J) (I K : Finset Idx)

/-- Inclusion E_I ⊆ E_K as a subspace. -/
def supported : Submodule ℝ (Coeff (FinFam data K)) where
  carrier := {e | ∀ i : ↥K, i.val ∉ I → e i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro e f he hf i hi
    rw [Pi.add_apply, he i hi, hf i hi, add_zero]
  smul_mem' := by
    intro c e he i hi
    rw [Pi.smul_apply, he i hi, smul_zero]

theorem supported_self : supported data I I = ⊤ := by
  apply eq_top_iff.mpr
  exact fun _ _ i hi => (hi i.property).elim

def outside [DecidableEq Idx] : Coeff (FinFam data K) →ₗ[ℝ] Coeff (FinFam data (K \ I)) where
  toFun e j := e ⟨j.val,(Finset.mem_sdiff.mp j.property).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem outside_ker [DecidableEq Idx] :
    LinearMap.ker (outside data I K) = supported data I K := by
  ext e
  change outside data I K e = 0 ↔ ∀ i : ↥K, i.val ∉ I → e i = 0
  constructor
  · intro h i hi
    exact congrFun h ⟨i.val,Finset.mem_sdiff.mpr ⟨i.property,hi⟩⟩
  · exact fun h => funext fun j => h ⟨j.val,(Finset.mem_sdiff.mp j.property).1⟩
      (Finset.mem_sdiff.mp j.property).2

theorem outside_onto [DecidableEq Idx] : Function.Surjective (outside data I K) := by
  intro e
  refine ⟨fun i => if h : i.val ∈ K \ I then e ⟨i.val,h⟩ else 0, ?_⟩
  funext j
  change (if h : j.val ∈ K \ I then e ⟨j.val,h⟩ else 0) = e j
  rw [dif_pos j.property]

def remainder [DecidableEq Idx] :
    (Coeff (FinFam data K) ⧸ supported data I K) ≃ₗ[ℝ] Coeff (FinFam data (K \ I)) :=
  (Submodule.quotEquivOfEq _ _ (outside_ker data I K).symm).trans
    ((outside data I K).quotKerEquivOfSurjective (outside_onto data I K))

theorem zero_iff [DecidableEq Idx] (x : ThickenedMapSpace J β (FinFam data K)) :
    x ∈ zeroLocus data β I K ↔ outside data I K (sAll x) = 0 := by
  rw [← LinearMap.mem_ker, outside_ker]
  rfl

end Vertical
end ImplicitAtlas.Full.GW
end
