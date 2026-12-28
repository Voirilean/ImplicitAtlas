import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Step
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Germ
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces

/-!
Chart independence of the product orientation germ (Pardon, arXiv:1309.2370v6, Def. 4.1.3,
Def. 7.2.4): if the product germ relation holds on one pair of charts, it holds on every pair.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
  (exists_model_at exists_zero_above exists_compact_nhd_in)
open ImplicitAtlas.Full.FA.ResolutionPullback.Orient (LineIso germProd_transport)
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3200000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

/-! ## The group action on the charts -/

section Act

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  (A : GA.Atlas X ι d) (I : Finset ι)

/-- The action of `g` on the chart as a comparison of orientation lines. -/
def actLine (g : GA.Gamma A.lab I) : LineIso A I A I where
  chi :=
    { toFun := GA.regCont A I g
      invFun := GA.regCont A I g⁻¹
      left_inv := fun y => by
        change A.regularAct I g⁻¹ (A.regularAct I g y) = y
        rw [GA.regularAct_mul, inv_mul_cancel, GA.regularAct_one]
      right_inv := fun y => by
        change A.regularAct I g (A.regularAct I g⁻¹ y) = y
        rw [GA.regularAct_mul, mul_inv_cancel, GA.regularAct_one]
      continuous_toFun := (GA.regCont A I g).continuous
      continuous_invFun := (GA.regCont A I g⁻¹).continuous }
  beta :=
    { toFun := GA.bdCont A I g
      invFun := GA.bdCont A I g⁻¹
      left_inv := fun y => by
        have := congrArg (fun f : C(GA.BoundaryRegular A I, GA.BoundaryRegular A I) => f y)
          (GA.bdCont_mul A I g⁻¹ g)
        rw [inv_mul_cancel, GA.bdCont_one] at this
        exact this.symm
      right_inv := fun y => by
        have := congrArg (fun f : C(GA.BoundaryRegular A I, GA.BoundaryRegular A I) => f y)
          (GA.bdCont_mul A I g g⁻¹)
        rw [mul_inv_cancel, GA.bdCont_one] at this
        exact this.symm
      continuous_toFun := (GA.bdCont A I g).continuous
      continuous_invFun := (GA.bdCont A I g⁻¹).continuous }
  beta_val _ := rfl
  bd y := (GA.regularAct_mem_bd_iff A I y g).symm
  dim := rfl
  line y := GA.chartTransport A ℤ I y g
  line_bd y hb hb' v := by
    apply heq_of_eq
    dsimp only
    rw [GA.chartTransport_of_bd A ℤ I y hb g]
    unfold FA.bdPart
    simp only [LinearMap.comp_apply]
    refine (eqToHom_hh _ _).trans ?_
    rfl
  line_int y hb hb' v := by
    apply heq_of_eq
    dsimp only
    rw [GA.chartTransport_of_not_bd A ℤ I y hb g]
    unfold FA.intPart
    simp only [LinearMap.comp_apply]
    refine (eqToHom_hh _ _).trans ?_
    rfl

end Act

theorem exists_pushes {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (f : C(U, V)) (u : U)
    (v : V) {n m : ℕ} (h : n = m) (hm : Set.MapsTo f {u}ᶜ {v}ᶜ) (a : pointH ℤ u n) :
    ∃ b : pointH ℤ v m, PushesTo f u v a b := by
  subst h
  exact ⟨pointMap ℤ u v n f hm a, fun _ => HEq.rfl⟩

/-! ## Product charts -/

section Ctx

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  (P : ProdCtx A₁ A₂ A₃)

/-- The product chart map on regular loci. -/
def ProdCtx.prodC (I : Finset ι₁) (J : Finset ι₂) :
    C(A₁.Regular I × A₂.Regular J, A₃.Regular (P.K I J)) :=
  ⟨P.reg I J, (P.reg I J).continuous⟩

theorem ProdCtx.dimE_K (I : Finset ι₁) (J : Finset ι₂) :
    GA.dimE A₃.lab (P.K I J) = GA.dimE A₁.lab I + GA.dimE A₂.lab J := by
  have hdim : ∀ (a : ι₃) (b : ι₁), FA.labelAt A₃.lab a = FA.labelAt A₁.lab b →
      A₃.lab.dim a = A₁.lab.dim b := by
    intro a b h
    obtain ⟨-, c, -⟩ := exists_labelEquiv A₁.lab A₃.lab b a h
    exact (LinearEquiv.finrank_eq c.toLinearEquiv).symm
  have hdim2 : ∀ (a : ι₃) (b : ι₂), FA.labelAt A₃.lab a = FA.labelAt A₂.lab b →
      A₃.lab.dim a = A₂.lab.dim b := by
    intro a b h
    obtain ⟨-, c, -⟩ := exists_labelEquiv A₂.lab A₃.lab b a h
    exact (LinearEquiv.finrank_eq c.toLinearEquiv).symm
  unfold GA.dimE
  rw [Finset.sum_image (fun x _ y _ h => P.finj h), Finset.sum_disj_sum]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => hdim _ _ (P.lab1 a))
    (Finset.sum_congr rfl fun b _ => hdim2 _ _ (P.lab2 b))

theorem ProdCtx.exists_obsC (I : Finset ι₁) (J : Finset ι₂) :
    ∃ φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)),
      ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ := by
  obtain ⟨φ, h0, h1, h2⟩ := P.exists_obs I J
  exact ⟨⟨φ, φ.continuous⟩, φ.injective, h0, fun p a => h1 p a _, fun p b => h2 p b _⟩

theorem ProdCtx.obs_unique (I : Finset ι₁) (J : Finset ι₂)
    (φ ψ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (hψ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J ψ) : φ = ψ := by
  refine ContinuousMap.ext fun p => ?_
  funext ⟨k, hk⟩
  rcases P.mem_K hk with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact eq_of_heq ((hφ.2.2.1 p ⟨a, ha⟩).trans (hψ.2.2.1 p ⟨a, ha⟩).symm)
  · exact eq_of_heq ((hφ.2.2.2 p ⟨b, hb⟩).trans (hψ.2.2.2 p ⟨b, hb⟩).symm)

theorem ProdCtx.exists_gamma (I : Finset ι₁) (J : Finset ι₂) (g₁ : GA.Gamma A₁.lab I)
    (g₂ : GA.Gamma A₂.lab J) :
    ∃ g₃ : GA.Gamma A₃.lab (P.K I J),
      (∀ a : ↥I, HEq (g₃ ⟨P.f (Sum.inl a.1),
        Finset.mem_image_of_mem P.f (Finset.inl_mem_disjSum.mpr a.2)⟩) (g₁ a)) ∧
      (∀ b : ↥J, HEq (g₃ ⟨P.f (Sum.inr b.1),
        Finset.mem_image_of_mem P.f (Finset.inr_mem_disjSum.mpr b.2)⟩) (g₂ b)) := by
  have h : ∀ k : ↥(P.K I J), ∃ c : A₃.lab.Γ k.1,
      (∀ a : ↥I, P.f (.inl a.1) = k.1 → HEq c (g₁ a)) ∧
      (∀ b : ↥J, P.f (.inr b.1) = k.1 → HEq c (g₂ b)) := by
    rintro ⟨k, hk⟩
    rcases P.mem_K hk with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨ge, -, hge, -, -⟩ := exists_labelEquiv A₁.lab A₃.lab a _ (P.lab1 a)
      refine ⟨ge (g₁ ⟨a, ha⟩), fun a' h => ?_, fun b' h => absurd (P.finj h) (by simp)⟩
      obtain ⟨a', ha'⟩ := a'
      obtain rfl : a' = a := Sum.inl_injective (P.finj h)
      exact hge _
    · obtain ⟨ge, -, hge, -, -⟩ := exists_labelEquiv A₂.lab A₃.lab b _ (P.lab2 b)
      refine ⟨ge (g₂ ⟨b, hb⟩), fun a' h => absurd (P.finj h) (by simp), fun b' h => ?_⟩
      obtain ⟨b', hb'⟩ := b'
      obtain rfl : b' = b := Sum.inr_injective (P.finj h)
      exact hge _
  choose g₃ h1 h2 using h
  exact ⟨g₃, fun a => h1 _ a rfl, fun b => h2 _ b rfl⟩

theorem ProdCtx.obs_equivariant (I : Finset ι₁) (J : Finset ι₂) (g₁ : GA.Gamma A₁.lab I)
    (g₂ : GA.Gamma A₂.lab J) (g₃ : GA.Gamma A₃.lab (P.K I J))
    (hg₁ : ∀ a : ↥I, HEq (g₃ ⟨P.f (Sum.inl a.1),
      Finset.mem_image_of_mem P.f (Finset.inl_mem_disjSum.mpr a.2)⟩) (g₁ a))
    (hg₂ : ∀ b : ↥J, HEq (g₃ ⟨P.f (Sum.inr b.1),
      Finset.mem_image_of_mem P.f (Finset.inr_mem_disjSum.mpr b.2)⟩) (g₂ b))
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (p : GA.E A₁.lab I × GA.E A₂.lab J) :
    φ (GA.rhoMap A₁.lab I g₁ p.1, GA.rhoMap A₂.lab J g₂ p.2) =
      GA.rhoMap A₃.lab (P.K I J) g₃ (φ p) := by
  funext ⟨k, hk⟩
  rcases P.mem_K hk with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨ge, ve, hge, hve, hρ⟩ := exists_labelEquiv A₁.lab A₃.lab a _ (P.lab1 a)
    have e1 : φ p ⟨P.f (.inl a), hk⟩ = ve (p.1 ⟨a, ha⟩) :=
      eq_of_heq ((hφ.2.2.1 p ⟨a, ha⟩).trans (hve _).symm)
    have e2 : g₃ ⟨P.f (.inl a), hk⟩ = ge (g₁ ⟨a, ha⟩) :=
      eq_of_heq ((hg₁ ⟨a, ha⟩).trans (hge _).symm)
    change _ = A₃.lab.ρ (P.f (.inl a)) (g₃ ⟨P.f (.inl a), hk⟩) (φ p ⟨P.f (.inl a), hk⟩)
    rw [e1, e2, hρ]
    exact eq_of_heq ((hφ.2.2.1 _ ⟨a, ha⟩).trans (hve _).symm)
  · obtain ⟨ge, ve, hge, hve, hρ⟩ := exists_labelEquiv A₂.lab A₃.lab b _ (P.lab2 b)
    have e1 : φ p ⟨P.f (.inr b), hk⟩ = ve (p.2 ⟨b, hb⟩) :=
      eq_of_heq ((hφ.2.2.2 p ⟨b, hb⟩).trans (hve _).symm)
    have e2 : g₃ ⟨P.f (.inr b), hk⟩ = ge (g₂ ⟨b, hb⟩) :=
      eq_of_heq ((hg₂ ⟨b, hb⟩).trans (hge _).symm)
    change _ = A₃.lab.ρ (P.f (.inr b)) (g₃ ⟨P.f (.inr b), hk⟩) (φ p ⟨P.f (.inr b), hk⟩)
    rw [e1, e2, hρ]
    exact eq_of_heq ((hφ.2.2.2 _ ⟨b, hb⟩).trans (hve _).symm)

/-- Coordinates of the product identification after enlarging the left chart. -/
theorem ProdCtx.coords_left {I I' : Finset ι₁} (J : Finset ι₂) (hI : I ⊆ I')
    (hK : P.K I J ⊆ P.K I' J)
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (φ' : C(GA.E A₁.lab I' × GA.E A₂.lab J, GA.E A₃.lab (P.K I' J)))
    (hφ' : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I' J φ')
    (ψ : GA.E A₁.lab (I' \ I) ≃ₜ GA.E A₃.lab (P.K I' J \ P.K I J))
    (hψ : ∀ t (a : ↥(I' \ I)) (hm : P.f (.inl a.1) ∈ P.K I' J \ P.K I J),
      HEq (ψ t ⟨P.f (.inl a.1), hm⟩) (t a))
    (a : GA.E A₁.lab I) (t : GA.E A₁.lab (I' \ I)) (b : GA.E A₂.lab J) :
    GA.NormalProduct.coordinates A₃.lab hK
        (φ' ((GA.NormalProduct.coordinates A₁.lab hI).symm (a, t), b)) =
      (φ (a, b), ψ t) := by
  obtain ⟨z, hz⟩ : ∃ z, z = (GA.NormalProduct.coordinates A₁.lab hI).symm (a, t) := ⟨_, rfl⟩
  rw [← hz]
  refine Prod.ext ?_ ?_
  · funext ⟨k, hk⟩
    change φ' (z, b) ⟨k, hK hk⟩ = φ (a, b) ⟨k, hk⟩
    rcases P.mem_K hk with ⟨a0, ha0, rfl⟩ | ⟨b0, hb0, rfl⟩
    · have e : z ⟨a0, hI ha0⟩ = a ⟨a0, ha0⟩ := by
        rw [hz]
        exact dif_pos ha0
      exact eq_of_heq ((hφ'.2.2.1 (z, b) ⟨a0, hI ha0⟩).trans
        ((heq_of_eq e).trans (hφ.2.2.1 (a, b) ⟨a0, ha0⟩).symm))
    · exact eq_of_heq ((hφ'.2.2.2 (z, b) ⟨b0, hb0⟩).trans (hφ.2.2.2 (a, b) ⟨b0, hb0⟩).symm)
  · funext ⟨k, hk⟩
    have hk' := Finset.mem_sdiff.mp hk
    change φ' (z, b) ⟨k, hk'.1⟩ = ψ t ⟨k, hk⟩
    obtain ⟨a0, ha0, rfl⟩ : ∃ a0 ∈ I' \ I, P.f (.inl a0) = k := by
      rcases P.mem_K hk'.1 with ⟨a0, ha, rfl⟩ | ⟨b0, hb, rfl⟩
      · exact ⟨a0, Finset.mem_sdiff.mpr ⟨ha, fun h => hk'.2 (P.mem_inl h)⟩, rfl⟩
      · exact absurd (P.mem_inr hb) hk'.2
    have hm := Finset.mem_sdiff.mp ha0
    have e : z ⟨a0, hm.1⟩ = t ⟨a0, ha0⟩ := by
      rw [hz]
      exact dif_neg hm.2
    exact eq_of_heq ((hφ'.2.2.1 (z, b) ⟨a0, hm.1⟩).trans
      ((heq_of_eq e).trans (hψ t ⟨a0, ha0⟩ hk).symm))

/-- Coordinates of the product identification after enlarging the right chart. -/
theorem ProdCtx.coords_right (I : Finset ι₁) {J J' : Finset ι₂} (hJ : J ⊆ J')
    (hK : P.K I J ⊆ P.K I J')
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (φ' : C(GA.E A₁.lab I × GA.E A₂.lab J', GA.E A₃.lab (P.K I J')))
    (hφ' : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J' φ')
    (ψ : GA.E A₂.lab (J' \ J) ≃ₜ GA.E A₃.lab (P.K I J' \ P.K I J))
    (hψ : ∀ t (b : ↥(J' \ J)) (hm : P.f (.inr b.1) ∈ P.K I J' \ P.K I J),
      HEq (ψ t ⟨P.f (.inr b.1), hm⟩) (t b))
    (a : GA.E A₁.lab I) (b : GA.E A₂.lab J) (t : GA.E A₂.lab (J' \ J)) :
    GA.NormalProduct.coordinates A₃.lab hK
        (φ' (a, (GA.NormalProduct.coordinates A₂.lab hJ).symm (b, t))) =
      (φ (a, b), ψ t) := by
  obtain ⟨z, hz⟩ : ∃ z, z = (GA.NormalProduct.coordinates A₂.lab hJ).symm (b, t) := ⟨_, rfl⟩
  rw [← hz]
  refine Prod.ext ?_ ?_
  · funext ⟨k, hk⟩
    change φ' (a, z) ⟨k, hK hk⟩ = φ (a, b) ⟨k, hk⟩
    rcases P.mem_K hk with ⟨a0, ha0, rfl⟩ | ⟨b0, hb0, rfl⟩
    · exact eq_of_heq ((hφ'.2.2.1 (a, z) ⟨a0, ha0⟩).trans (hφ.2.2.1 (a, b) ⟨a0, ha0⟩).symm)
    · have e : z ⟨b0, hJ hb0⟩ = b ⟨b0, hb0⟩ := by
        rw [hz]
        exact dif_pos hb0
      exact eq_of_heq ((hφ'.2.2.2 (a, z) ⟨b0, hJ hb0⟩).trans
        ((heq_of_eq e).trans (hφ.2.2.2 (a, b) ⟨b0, hb0⟩).symm))
  · funext ⟨k, hk⟩
    have hk' := Finset.mem_sdiff.mp hk
    change φ' (a, z) ⟨k, hk'.1⟩ = ψ t ⟨k, hk⟩
    obtain ⟨b0, hb0, rfl⟩ : ∃ b0 ∈ J' \ J, P.f (.inr b0) = k := by
      rcases P.mem_K hk'.1 with ⟨a0, ha, rfl⟩ | ⟨b0, hb, rfl⟩
      · exact absurd (P.mem_inl ha) hk'.2
      · exact ⟨b0, Finset.mem_sdiff.mpr ⟨hb, fun h => hk'.2 (P.mem_inr h)⟩, rfl⟩
    have hm := Finset.mem_sdiff.mp hb0
    have e : z ⟨b0, hm.1⟩ = t ⟨b0, hb0⟩ := by
      rw [hz]
      exact dif_neg hm.2
    exact eq_of_heq ((hφ'.2.2.2 (a, z) ⟨b0, hm.1⟩).trans
      ((heq_of_eq e).trans (hψ t ⟨b0, hb0⟩ hk).symm))

end Ctx

/-! ## The germ relation on a pair of charts -/

section Germ

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  (P : ProdCtx A₁ A₂ A₃)
  {O₁ : GA.OrientationSystem X₁ ℤ} {e₁ : GA.OrientationIdentification A₁ ℤ O₁}
  (he₁ : GA.CompatibleIdentification A₁ ℤ O₁ e₁)
  {O₂ : GA.OrientationSystem X₂ ℤ} {e₂ : GA.OrientationIdentification A₂ ℤ O₂}
  (he₂ : GA.CompatibleIdentification A₂ ℤ O₂ e₂)
  {O₃ : GA.OrientationSystem X₃ ℤ} {e₃ : GA.OrientationIdentification A₃ ℤ O₃}
  (he₃ : GA.CompatibleIdentification A₃ ℤ O₃ e₃)
  (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) (v₁ : O₁.fiber x₁) (v₂ : O₂.fiber x₂) (v₃ : O₃.fiber x₃)
  (l : RelativeShuffleLeibniz ℤ)

include he₁ he₃ in
/-- Enlarging the left chart does not change the germ relation. -/
theorem germ_left {I I' : Finset ι₁} {J : Finset ι₂} (hI : I ⊆ I')
    (y : A₁.Regular I) (z : A₁.Regular I') (y' : A₂.Regular J)
    (pf : GA.Foot A₁.transitions I I' z.val y.val)
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (φ' : C(GA.E A₁.lab I' × GA.E A₂.lab J, GA.E A₃.lab (P.K I' J)))
    (hφ' : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I' J φ')
    (footz : GA.Foot A₁.transitions ∅ I' z.val (A₁.base x₁))
    (footy' : GA.Foot A₂.transitions ∅ J y'.val (A₂.base x₂))
    (foot₃' : GA.Foot A₃.transitions ∅ (P.K I' J) (P.reg I' J (z, y')).val (A₃.base x₃))
    (footy : GA.Foot A₁.transitions ∅ I y.val (A₁.base x₁))
    (foot₃ : GA.Foot A₃.transitions ∅ (P.K I J) (P.reg I J (y, y')).val (A₃.base x₃)) :
    ∃ Φ : GA.ObsLine A₁.lab I ℤ → GA.ObsLine A₁.lab I' ℤ, Function.Surjective Φ ∧
      ∀ (w : GA.ObsLine A₁.lab I ℤ) (w' : GA.ObsLine A₂.lab J ℤ)
        (W : GA.ObsLine A₃.lab (P.K I J) ℤ) (W' : GA.ObsLine A₃.lab (P.K I' J) ℤ),
        PushesTo φ (0, 0) 0
          (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I)
            (GA.dimE A₂.lab J) w w') (m := GA.dimE A₃.lab (P.K I J)) W →
        PushesTo φ' (0, 0) 0
          (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I') (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I')
            (GA.dimE A₂.lab J) (Φ w) w') (m := GA.dimE A₃.lab (P.K I' J)) W' →
        (GermProd l (P.prodC I' J) z y' (paritySign ((GA.dimE A₁.lab I' : ℤ) * d₂))
            (e₁ I' x₁ z footz v₁ (Φ w)) (e₂ J x₂ y' footy' v₂ w')
            (e₃ (P.K I' J) x₃ (P.reg I' J (z, y')) foot₃' v₃ W') ↔
          GermProd l (P.prodC I J) y y' (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂))
            (e₁ I x₁ y footy v₁ w) (e₂ J x₂ y' footy' v₂ w')
            (e₃ (P.K I J) x₃ (P.reg I J (y, y')) foot₃ v₃ W)) := by
  obtain ⟨u₁, ex₁, val₁⟩ := value_extW ℤ he₁
  obtain ⟨u₃, ex₃, val₃⟩ := value_extW ℤ he₃
  obtain ⟨c⟩ := ex₁ I I' hI y z pf
  obtain ⟨ψ, hψ, hψ0⟩ := P.exists_compl_left I I' J
  obtain ⟨hpf₃, c₃, hsrc, hch⟩ := P.exists_model_left hI y z y' pf c ψ hψ hψ0
  have hK : P.K I J ⊆ P.K I' J := P.K_mono hI (Finset.Subset.refl J)
  have hsum : GA.dimE A₁.lab I' = GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I) :=
    GA.NormalProduct.sum_dim A₁.lab hI
  have hsum₃ : GA.dimE A₃.lab (P.K I' J) =
      GA.dimE A₃.lab (P.K I J) + GA.dimE A₃.lab (P.K I' J \ P.K I J) :=
    GA.NormalProduct.sum_dim A₃.lab hK
  have hm₃ : GA.dimE A₃.lab (P.K I' J \ P.K I J) = GA.dimE A₁.lab (I' \ I) := by
    have a := hsum₃
    rw [P.dimE_K, P.dimE_K] at a
    omega
  have hn₁ : GA.regDim A₁ I' = GA.regDim A₁ I + GA.dimE A₁.lab (I' \ I) := by
    have h0 := (A₁.regular_dimension I y.val y.property).1
    unfold GA.regDim
    omega
  have hnK : GA.regDim A₃ (P.K I J) = GA.regDim A₁ I + GA.regDim A₂ J := P.regDim_eq I J y y'
  have hnK' : GA.regDim A₃ (P.K I' J) =
      GA.regDim A₃ (P.K I J) + GA.dimE A₃.lab (P.K I' J \ P.K I J) := by
    have h0 := (A₃.regular_dimension (P.K I J) (P.reg I J (y, y')).val
      (P.reg I J (y, y')).property).1
    unfold GA.regDim
    omega
  have hcz : c.chart z = (y, 0) := c.atPoint
  obtain ⟨Uq, Vq, hUq, hVq, hyU, h0V, hsub⟩ := isOpen_prod_iff.mp c.chart.open_target y 0
    (by rw [← hcz]; exact c.chart.map_source c.atSource)
  obtain ⟨U3, V3, hU3, hV3, hy3, h03, hsub3⟩ := isOpen_prod_iff.mp c₃.chart.open_target
    (P.reg I J (y, y')) 0 (by rw [← c₃.atPoint]; exact c₃.chart.map_source c₃.atSource)
  obtain ⟨D, hDc, h0D, hDV, ee, heD, he0, hbij⟩ := exists_normal_cycle ℤ A₁.lab (I' \ I)
    (Vq ∩ ψ ⁻¹' V3) (hVq.inter (hV3.preimage ψ.continuous))
    ⟨h0V, by rw [Set.mem_preimage, hψ0]; exact h03⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ,
      ε = paritySign ((GA.dimE A₁.lab (I' \ I) * GA.dimE A₂.lab J : ℕ) : ℤ) := ⟨_, rfl⟩
  have hεs : ε * ε = 1 := by
    rw [hε]
    exact paritySign_sq _
  obtain ⟨ee', heD', he0', hbij', htr⟩ := transfer_normal_cycle ℤ ψ hψ0 (GA.dimE A₁.lab (I' \ I))
    (GA.dimE A₃.lab (P.K I' J \ P.K I J)) hm₃.symm ε hεs D ee heD he0 hbij
  obtain ⟨ψc, hψc⟩ : ∃ ψc : C(GA.E A₁.lab (I' \ I), GA.E A₃.lab (P.K I' J \ P.K I J)),
      ∀ t, ψc t = ψ t := ⟨⟨ψ, ψ.continuous⟩, fun _ => rfl⟩
  have ψinj : Function.Injective ψc := fun a b h => ψ.injective (by rw [← hψc, ← hψc, h])
  refine ⟨extW ℤ u₁.toNormalProductLaws I I' hI
      (cl ℤ ({0}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee),
    extW_surj ℤ _ _ _ hI _ hbij, fun w w' W W' hW hW' => ?_⟩
  -- the obstruction coordinates
  have hWW : W' = extW ℤ u₃.toNormalProductLaws (P.K I J) (P.K I' J) hK
      (cl ℤ ({0}ᶜ : Set (GA.E A₃.lab (P.K I' J \ P.K I J)))
        (GA.dimE A₃.lab (P.K I' J \ P.K I J)) ee') W := by
    refine eq_extW ℤ _ _ _ hK _ W W' ?_
    have hφ0 : φ (0, 0) = 0 := hφ.2.1
    have hφ'0 : φ' (0, 0) = 0 := hφ'.2.1
    have hφm : Set.MapsTo φ {((0 : GA.E A₁.lab I), (0 : GA.E A₂.lab J))}ᶜ {0}ᶜ :=
      fun p hp h => hp (hφ.1 (h.trans hφ0.symm))
    have hφ'm : Set.MapsTo φ' {((0 : GA.E A₁.lab I'), (0 : GA.E A₂.lab J))}ᶜ {0}ᶜ :=
      fun p hp h => hp (hφ'.1 (h.trans hφ'0.symm))
    have hψ00 : ψc 0 = 0 := by rw [hψc, hψ0]
    have hψm : Set.MapsTo ψc {(0 : GA.E A₁.lab (I' \ I))}ᶜ {0}ᶜ :=
      fun p hp h => hp (ψinj (h.trans hψ00.symm))
    have hz₁ : (GA.NormalProduct.coordinates A₁.lab hI) 0 = (0, 0) :=
      GA.NormalProduct.coordinates_zero A₁.lab hI
    have hz₃ : (GA.NormalProduct.coordinates A₃.lab hK) 0 = (0, 0) :=
      GA.NormalProduct.coordinates_zero A₃.lab hK
    have hk₁ : Set.MapsTo (⟨GA.NormalProduct.coordinates A₁.lab hI,
        (GA.NormalProduct.coordinates A₁.lab hI).continuous⟩ :
        C(GA.E A₁.lab I', GA.E A₁.lab I × GA.E A₁.lab (I' \ I))) {0}ᶜ {(0, 0)}ᶜ :=
      fun p hp h => hp ((GA.NormalProduct.coordinates A₁.lab hI).injective (h.trans hz₁.symm))
    have hk₃ : Set.MapsTo (⟨GA.NormalProduct.coordinates A₃.lab hK,
        (GA.NormalProduct.coordinates A₃.lab hK).continuous⟩ :
        C(GA.E A₃.lab (P.K I' J), GA.E A₃.lab (P.K I J) × GA.E A₃.lab (P.K I' J \ P.K I J)))
        {0}ᶜ {(0, 0)}ᶜ :=
      fun p hp h => hp ((GA.NormalProduct.coordinates A₃.lab hK).injective (h.trans hz₃.symm))
    obtain ⟨Φw, hΦw⟩ : ∃ Φw : pointH ℤ (0 : GA.E A₁.lab I')
        (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I)),
        HEq Φw (extW ℤ u₁.toNormalProductLaws I I' hI
          (cl ℤ ({0}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee) w) := by
      rw [← hsum]
      exact ⟨_, HEq.rfl⟩
    have hA : HEq (pointMap ℤ (0 : GA.E A₁.lab I') (0, 0)
        (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I)) _ hk₁ Φw)
        (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₁.lab (I' \ I))
          (GA.dimE A₁.lab I) (GA.dimE A₁.lab (I' \ I)) w
          (cl ℤ ({0}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee)) := by
      refine (point_map_heq ℤ _ _ _ hk₁ hsum.symm _ _ hΦw).trans ?_
      refine (point_map_target ℤ _ hz₁.symm _ hk₁
        (fun p hp h => hk₁ hp (h.trans hz₁)) _ _).trans ?_
      exact extW_coords ℤ u₁.toNormalProductLaws I I' hI _ w
    have X := obs_exchange_left l (GA.NormalProduct.coordinates A₁.lab hI)
      (GA.NormalProduct.coordinates A₃.lab hK) φ φ' ψc
      (fun a t b => by
        rw [hψc]
        exact P.coords_left J hI hK φ hφ φ' hφ' ψ hψ a t b)
      0 0 0 0 0 0 0 hz₁ hφ'm hφm hψm (GA.dimE A₁.lab I) (GA.dimE A₁.lab (I' \ I))
      (GA.dimE A₂.lab J) Φw w _ w' hk₁ hk₃ hA
    have L1 : HEq (pointHomeomorph ℤ (GA.NormalProduct.coordinates A₃.lab hK) 0
        (GA.dimE A₃.lab (P.K I' J)) W')
        (pointMap ℤ (0 : GA.E A₃.lab (P.K I' J)) (0, 0)
          (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I) + GA.dimE A₂.lab J) _ hk₃
          (pointMap ℤ (0, 0) 0
            (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I) + GA.dimE A₂.lab J) φ' hφ'm
            (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I') (0 : GA.E A₂.lab J)
              (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I)) (GA.dimE A₂.lab J) Φw w'))) := by
      have hdeg : GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I) + GA.dimE A₂.lab J =
          GA.dimE A₃.lab (P.K I' J) := by
        rw [P.dimE_K, ← hsum]
      have inner : HEq (pointMap ℤ (0, 0) 0
          (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I) + GA.dimE A₂.lab J) φ' hφ'm
          (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I') (0 : GA.E A₂.lab J)
            (GA.dimE A₁.lab I + GA.dimE A₁.lab (I' \ I)) (GA.dimE A₂.lab J) Φw w')) W' :=
        (point_map_heq ℤ _ _ φ' hφ'm (by rw [← hsum]) _ _
          (cross_heq ℤ l (0 : GA.E A₁.lab I') (0 : GA.E A₂.lab J) hsum.symm rfl _ _ hΦw
            w' w' HEq.rfl)).trans (hW' hφ'm)
      refine HEq.symm ?_
      refine (point_map_heq ℤ _ _ _ hk₃ hdeg _ _ inner).trans ?_
      exact point_map_target ℤ _ hz₃.symm _ hk₃ (fun p hp h => hk₃ hp (h.trans hz₃)) _ _
    refine L1.trans (X.trans (HEq.symm ?_))
    refine cross_heq ℤ u₃.leibniz (0 : GA.E A₃.lab (P.K I J))
      (0 : GA.E A₃.lab (P.K I' J \ P.K I J)) (P.dimE_K I J) hm₃ _ _ (hW hφm).symm _ _ ?_
    have T := htr 0 he0 ψc hψc 0 hψ0 hψm
    refine T.trans (heq_of_eq ?_)
    rw [negPow_smul_eq, hε]
    exact int_smul_eq_zsmul _ _ _
  -- the cycles
  obtain ⟨K₁, h₁, cy₁, r₁⟩ := exists_cycle (A := A₁) (I := I) y (e₁ I x₁ y footy v₁ w)
  obtain ⟨K₂, h₂, cy₂, r₂⟩ := exists_cycle (A := A₂) (I := J) y' (e₂ J x₂ y' footy' v₂ w')
  obtain ⟨K₃, h₃, cy₃, r₃⟩ := exists_cycle (A := A₃) (I := P.K I J) (P.reg I J (y, y'))
    (e₃ (P.K I J) x₃ (P.reg I J (y, y')) foot₃ v₃ W)
  obtain ⟨k₁, hk₁c, hyk₁, hk₁s⟩ := exists_compact_nhd_in A₁ I y (Uq ∩ interior K₁.1)
    (hUq.inter isOpen_interior) ⟨hyU, h₁⟩
  obtain ⟨k₃, hk₃c, hyk₃, hk₃s⟩ := exists_compact_nhd_in A₃ (P.K I J) (P.reg I J (y, y'))
    (U3 ∩ interior K₃.1) (hU3.inter isOpen_interior) ⟨hy3, h₃⟩
  obtain ⟨Ku₁, hz₁, hKu₁, hcr₁⟩ := cross_cycle_all A₁ ℤ u₁.toNormalProductLaws I I' hI y z c K₁
    D hDc h0D ee heD k₁ hk₁c hyk₁ (fun a ha => interior_subset (hk₁s ha).2)
    (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact hsub ⟨(hk₁s ha).1, (hDV hb).1⟩)
  have h0D' : (0 : GA.E A₃.lab (P.K I' J \ P.K I J)) ∈ interior (ψ '' D) := by
    rw [← ψ.image_interior]
    exact ⟨0, h0D, hψ0⟩
  obtain ⟨Ku₃, hz₃, hKu₃, hcr₃⟩ := cross_cycle_all A₃ ℤ u₃.toNormalProductLaws (P.K I J)
    (P.K I' J) hK (P.reg I J (y, y')) (P.reg I' J (z, y')) c₃ K₃ (ψ '' D)
    (hDc.image ψ.continuous) h0D' ee' heD' k₃ hk₃c hyk₃
    (fun a ha => interior_subset (hk₃s ha).2)
    (by
      rintro ⟨a, b⟩ ⟨ha, d, hd, rfl⟩
      exact hsub3 ⟨(hk₃s ha).1, (hDV hd).2⟩)
  obtain ⟨cu₁, hval₁, hint₁⟩ := hcr₁ cy₁
  obtain ⟨cu₃, hval₃, hint₃⟩ := hcr₃ cy₃
  have s₁ : cu₁.Represents z (interior_subset hz₁)
      (e₁ I' x₁ z footz v₁ (extW ℤ u₁.toNormalProductLaws I I' hI
        (cl ℤ ({0}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee) w)) := by
    rw [val₁ I I' hI y z x₁ footz pf footy c v₁ _ w]
    exact hval₁ y z pf c rfl (interior_subset hz₁) (interior_subset h₁) _ r₁
  have s₃ : cu₃.Represents (P.reg I' J (z, y')) (interior_subset hz₃)
      (e₃ (P.K I' J) x₃ (P.reg I' J (z, y')) foot₃' v₃ W') := by
    rw [hWW, val₃ (P.K I J) (P.K I' J) hK (P.reg I J (y, y')) (P.reg I' J (z, y')) x₃ foot₃'
      hpf₃ foot₃ c₃ v₃ _ W]
    exact hval₃ _ _ hpf₃ c₃ rfl (interior_subset hz₃) (interior_subset h₃) _ r₃
  -- the pointwise relation
  have pt : ∀ (p : A₁.Regular I' × A₂.Regular J) (hp1 : p.1 ∈ Ku₁.1)
      (hp3 : P.reg I' J p ∈ Ku₃.1) (q : A₁.Regular I) (t : GA.E A₁.lab (I' \ I)),
      c.chart p.1 = (q, t) → ∀ (b₁ : p.1.val ∉ A₁.charts.bd I') (b₂ : p.2.val ∉ A₂.charts.bd J)
        (b₃ : (P.reg I' J p).val ∉ A₃.charts.bd (P.K I' J)) (bq : q.val ∉ A₁.charts.bd I)
        (bγ : (P.reg I J (q, p.2)).val ∉ A₃.charts.bd (P.K I J))
        (mq : q ∈ K₁.1) (mr : P.reg I J (q, p.2) ∈ K₃.1)
        (a₁ : GA.chartLine A₁ I' p.1 ℤ) (a₂ : GA.chartLine A₂ J p.2 ℤ)
        (a₃ : GA.chartLine A₃ (P.K I' J) (P.reg I' J p) ℤ) (aα : GA.chartLine A₁ I q ℤ)
        (aγ : GA.chartLine A₃ (P.K I J) (P.reg I J (q, p.2)) ℤ),
        cu₁.Represents p.1 hp1 a₁ → cu₃.Represents (P.reg I' J p) hp3 a₃ →
        cy₁.Represents q mq aα → cy₃.Represents (P.reg I J (q, p.2)) mr aγ →
        (PushesTo (P.prodC I J) (q, p.2) (P.prodC I J (q, p.2))
            (pointCrossBilinear ℤ l q p.2 (GA.regDim A₁ I) (GA.regDim A₂ J) (intPart q bq aα)
              (intPart p.2 b₂ a₂))
            (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J (q, p.2)) bγ aγ) →
          PushesTo (P.prodC I' J) p (P.prodC I' J p)
            (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I') (GA.regDim A₂ J)
              (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))
            (paritySign ((GA.dimE A₁.lab I' : ℤ) * d₂) • intPart (P.reg I' J p) b₃ a₃)) ∧
        (t = 0 → PushesTo (P.prodC I' J) p (P.prodC I' J p)
            (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I') (GA.regDim A₂ J)
              (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))
            (paritySign ((GA.dimE A₁.lab I' : ℤ) * d₂) • intPart (P.reg I' J p) b₃ a₃) →
          PushesTo (P.prodC I J) (q, p.2) (P.prodC I J (q, p.2))
            (pointCrossBilinear ℤ l q p.2 (GA.regDim A₁ I) (GA.regDim A₂ J) (intPart q bq aα)
              (intPart p.2 b₂ a₂))
            (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J (q, p.2)) bγ aγ)) := by
    intro p hp1 hp3 q t hqt b₁ b₂ b₃ bq bγ mq mr a₁ a₂ a₃ aα aγ ha₁ ha₃ haα haγ
    obtain ⟨hs1, -, ht⟩ := hKu₁ p.1 hp1
    rw [hqt] at ht
    change t ∈ D at ht
    obtain ⟨hs3, -, -⟩ := hKu₃ _ hp3
    have hch3 : c₃.chart (P.reg I' J p) = (P.reg I J (q, p.2), ψ t) := by
      rw [hch p, hqt]
    obtain ⟨V1, hV1, T1⟩ := cross_at ℤ u₁.toNormalProductLaws I I' hI y z c K₁ Ku₁ ee cy₁ cu₁
      hint₁ hn₁ p.1 hp1 hs1 b₁ q t hqt mq bq aα haα
    obtain ⟨V3, hV3', T3⟩ := cross_at ℤ u₃.toNormalProductLaws (P.K I J) (P.K I' J) hK
      (P.reg I J (y, y')) (P.reg I' J (z, y')) c₃ K₃ Ku₃ ee' cy₃ cu₃ hint₃ hnK'
      (P.reg I' J p) hp3 hs3 b₃ (P.reg I J (q, p.2)) (ψ t) hch3 mr bγ aγ haγ
    have eV1 : intPart p.1 b₁ a₁ = V1 := by
      rw [represents_unique cu₁ p.1 hp1 a₁ _ ha₁ hV1]
      exact eqToHom_hh _ V1
    have eV3 : intPart (P.reg I' J p) b₃ a₃ = V3 := by
      rw [represents_unique cu₃ (P.reg I' J p) hp3 a₃ _ ha₃ hV3']
      exact eqToHom_hh _ V3
    obtain ⟨V1c, hV1c⟩ : ∃ V : pointH ℤ p.1 (GA.regDim A₁ I + GA.dimE A₁.lab (I' \ I)),
        HEq V V1 := by
      rw [← hn₁]
      exact ⟨_, HEq.rfl⟩
    have hdeg3 : GA.regDim A₃ (P.K I' J) = GA.regDim A₁ I + GA.regDim A₂ J +
        GA.dimE A₁.lab (I' \ I) := by
      rw [hnK', hnK, hm₃]
    obtain ⟨V3c, hV3c⟩ : ∃ V : pointH ℤ (P.reg I' J p)
        (GA.regDim A₁ I + GA.regDim A₂ J + GA.dimE A₁.lab (I' \ I)), HEq V V3 := by
      rw [← hdeg3]
      exact ⟨_, HEq.rfl⟩
    obtain ⟨γc, hγc⟩ : ∃ g : pointH ℤ (P.reg I J (q, p.2)) (GA.regDim A₁ I + GA.regDim A₂ J),
        HEq g (intPart (P.reg I J (q, p.2)) bγ aγ) := by
      rw [← hnK]
      exact ⟨_, HEq.rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : pointH ℤ (ψc t) (GA.dimE A₁.lab (I' \ I)),
        HEq θ (cl ℤ ({ψ t}ᶜ : Set (GA.E A₃.lab (P.K I' J \ P.K I J)))
          (GA.dimE A₃.lab (P.K I' J \ P.K I J)) ee') := by
      rw [hψc, ← hm₃]
      exact ⟨_, HEq.rfl⟩
    have hRt : RelC ℤ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee :=
      rel_mono (R := ℤ) (show Dᶜ ⊆ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) from
        fun x hx h => hx (by rw [Set.mem_singleton_iff.mp h]; exact ht)) heD
    have hg : Set.MapsTo ψc {t}ᶜ {ψc t}ᶜ := fun x hx h => hx (ψinj h)
    have Θ : negPow (GA.dimE A₁.lab (I' \ I) * GA.regDim A₂ J)
        (pointMap ℤ t (ψc t) (GA.dimE A₁.lab (I' \ I)) ψc hg
          (cl ℤ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee)) =
        paritySign ((GA.dimE A₁.lab (I' \ I) : ℤ) * d₂) • θ := by
      have T := htr t hRt ψc hψc (ψc t) (by rw [hψc]) hg
      have T' : HEq (cl ℤ ({ψc t}ᶜ : Set (GA.E A₃.lab (P.K I' J \ P.K I J)))
          (GA.dimE A₃.lab (P.K I' J \ P.K I J)) ee')
          (ε • pointMap ℤ t (ψc t) (GA.dimE A₁.lab (I' \ I)) ψc hg
            (cl ℤ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee)) :=
        T.trans (heq_of_eq (int_smul_eq_zsmul _ _ _))
      have hθ' : θ = ε • pointMap ℤ t (ψc t) (GA.dimE A₁.lab (I' \ I)) ψc hg
          (cl ℤ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee) := by
        refine eq_of_heq (hθ.trans (HEq.trans ?_ T'))
        rw [hψc]
      have hb : (GA.regDim A₂ J : ℤ) = d₂ + (GA.dimE A₂.lab J : ℤ) := by
        have h0 := (A₂.regular_dimension J y'.val y'.property).1
        unfold GA.regDim
        omega
      have key : pointMap ℤ t (ψc t) (GA.dimE A₁.lab (I' \ I)) ψc hg
          (cl ℤ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee) = ε • θ := by
        rw [hθ', smul_smul, hεs, one_smul]
      rw [key, negPow_smul_eq, smul_smul]
      congr 1
      rw [hε, ← paritySign_add]
      refine paritySign_congr _ _ ((GA.dimE A₁.lab (I' \ I) : ℤ) * GA.dimE A₂.lab J) ?_
      push_cast
      rw [hb]
      ring
    have hf : Set.MapsTo (P.prodC I J) {(q, p.2)}ᶜ {P.reg I J (q, p.2)}ᶜ :=
      fun x hx h => hx ((P.reg I J).injective h)
    have hf' : Set.MapsTo (P.prodC I' J) {(p.1, p.2)}ᶜ {P.reg I' J (p.1, p.2)}ᶜ :=
      fun x hx h => hx ((P.reg I' J).injective h)
    have T1' : HEq (pointTransport ℤ u₁.excision c.chart p.1 hs1
        (GA.regDim A₁ I + GA.dimE A₁.lab (I' \ I)) V1c)
        (pointCrossBilinear ℤ l q t (GA.regDim A₁ I) (GA.dimE A₁.lab (I' \ I)) (intPart q bq aα)
          (cl ℤ ({t}ᶜ : Set (GA.E A₁.lab (I' \ I))) (GA.dimE A₁.lab (I' \ I)) ee)) :=
      (transport_heq ℤ u₁.excision c.chart p.1 hs1 hn₁.symm _ _ hV1c).trans T1
    have T3' : HEq (pointTransport ℤ u₁.excision c₃.chart (P.reg I' J (p.1, p.2)) hs3
        (GA.regDim A₁ I + GA.regDim A₂ J + GA.dimE A₁.lab (I' \ I)) V3c)
        (pointCrossBilinear ℤ l (P.reg I J (q, p.2)) (ψc t)
          (GA.regDim A₁ I + GA.regDim A₂ J) (GA.dimE A₁.lab (I' \ I)) γc θ) := by
      refine (transport_heq ℤ u₁.excision c₃.chart _ hs3 hdeg3.symm _ _ hV3c).trans
        (T3.trans ?_)
      have key : ∀ (w0 : GA.E A₃.lab (P.K I' J \ P.K I J)) (hw0 : w0 = ψc t)
          (θ0 : pointH ℤ w0 (GA.dimE A₃.lab (P.K I' J \ P.K I J))) (h0 : HEq θ0 θ),
          HEq (pointCrossBilinear ℤ l (P.reg I J (q, p.2)) w0 (GA.regDim A₃ (P.K I J))
              (GA.dimE A₃.lab (P.K I' J \ P.K I J)) (intPart (P.reg I J (q, p.2)) bγ aγ) θ0)
            (pointCrossBilinear ℤ l (P.reg I J (q, p.2)) (ψc t)
              (GA.regDim A₁ I + GA.regDim A₂ J) (GA.dimE A₁.lab (I' \ I)) γc θ) := by
        intro w0 hw0 θ0 h0
        subst hw0
        exact cross_heq ℤ l _ _ hnK hm₃ _ _ hγc.symm _ _ h0
      exact key (ψ t) (hψc t).symm _ hθ.symm
    have CORE := core_left u₁.excision l c.chart c₃.chart (P.prodC I J) (P.prodC I' J) ψc
      (fun u w hu => (hsrc (u, w)).mpr hu) (fun u _ w => by
        rw [hψc]
        exact hch (u, w))
      (P.reg I J).injective (P.reg I' J).injective ψinj p.1 hs1 p.2 q t hqt
      (GA.regDim A₁ I) (GA.dimE A₁.lab (I' \ I)) (GA.regDim A₂ J) V1c (intPart p.2 b₂ a₂) V3c
      (intPart q bq aα) γc _ θ _ (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂)) (paritySign_sq _)
      T1' T3' hg Θ hf hf' _ rfl
    have hsign : paritySign ((GA.dimE A₁.lab I' : ℤ) * d₂) =
        paritySign ((GA.dimE A₁.lab (I' \ I) : ℤ) * d₂) *
          paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) := by
      rw [← paritySign_add]
      congr 1
      rw [hsum]
      push_cast
      ring
    have UL : HEq (pointMap ℤ (p.1, p.2) (P.reg I' J (p.1, p.2))
        (GA.regDim A₁ I + GA.dimE A₁.lab (I' \ I) + GA.regDim A₂ J) (P.prodC I' J) hf'
        (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I + GA.dimE A₁.lab (I' \ I))
          (GA.regDim A₂ J) V1c (intPart p.2 b₂ a₂)))
        (pointMap ℤ (p.1, p.2) (P.reg I' J (p.1, p.2)) (GA.regDim A₁ I' + GA.regDim A₂ J)
          (P.prodC I' J) hf'
          (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I') (GA.regDim A₂ J)
            (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))) :=
      point_map_heq ℤ _ _ _ hf' (by rw [hn₁]) _ _
        (cross_heq ℤ l p.1 p.2 hn₁.symm rfl _ _ (hV1c.trans (heq_of_eq eV1.symm)) _ _ HEq.rfl)
    have UR : HEq ((paritySign ((GA.dimE A₁.lab (I' \ I) : ℤ) * d₂) *
          paritySign ((GA.dimE A₁.lab I : ℤ) * d₂)) • V3c)
        (paritySign ((GA.dimE A₁.lab I' : ℤ) * d₂) • intPart (P.reg I' J p) b₃ a₃) := by
      rw [← hsign, eV3]
      have key : ∀ (n n' : ℕ) (h : n = n') (a : pointH ℤ (P.reg I' J p) n)
          (b : pointH ℤ (P.reg I' J p) n') (hab : HEq a b) (k : ℤ), HEq (k • a) (k • b) := by
        intro n n' h a b hab k
        subst h
        obtain rfl := eq_of_heq hab
        rfl
      exact key _ _ hdeg3.symm _ _ hV3c _
    have LL : ∀ (X : pointH ℤ (P.reg I J (q, p.2)) (GA.regDim A₁ I + GA.regDim A₂ J)),
        HEq X (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) •
          intPart (P.reg I J (q, p.2)) bγ aγ) ↔
        X = paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • γc := by
      have key : ∀ (n n' : ℕ) (h : n = n') (a : pointH ℤ (P.reg I J (q, p.2)) n)
          (b : pointH ℤ (P.reg I J (q, p.2)) n') (hab : HEq a b) (k : ℤ)
          (X : pointH ℤ (P.reg I J (q, p.2)) n), HEq X (k • b) ↔ X = k • a := by
        intro n n' h a b hab k X
        subst h
        obtain rfl := eq_of_heq hab
        exact heq_iff_eq
      exact fun X => key _ _ hnK.symm γc _ hγc _ X
    refine ⟨fun hlow => ?_, fun ht0 hup => ?_⟩
    · have X := (LL _).mp (hlow hf)
      have U := CORE.1 X
      intro h'
      exact UL.symm.trans (U.trans UR)
    · have U := hup hf'
      have X := CORE.2 ?_ (UL.trans (U.trans UR.symm))
      · intro h'
        exact (LL _).mpr X
      · have hc3 : c₃.chart (P.reg I' J p) = (P.reg I J (q, p.2), 0) := by
          rw [hch3, ht0, hψ0]
        have hzz : (P.reg I' J p).val ∈ GA.extraZero A₃.charts (P.K I J) (P.K I' J) := by
          intro a ha
          exact congrFun ((c₃.normal _ hs3).symm.trans (congrArg Prod.snd hc3))
            ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩
        have pfoot := c₃.slice _ hs3 hzz
        rw [hc3] at pfoot
        obtain ⟨c', -⟩ := exists_model_at A₃ hK c₃ (P.reg I J (q, p.2)) (P.reg I' J p) hs3 hc3
          pfoot
        have hb := u₃.interior (P.K I J) (P.K I' J) hK (P.reg I J (q, p.2)) (P.reg I' J p) pfoot
          c' bγ
        have key : ∀ (y0 : GA.E A₃.lab (P.K I' J \ P.K I J)) (hy : y0 = 0)
            (θ' : pointH ℤ y0 (GA.dimE A₁.lab (I' \ I))),
            HEq θ' (cl ℤ ({y0}ᶜ : Set (GA.E A₃.lab (P.K I' J \ P.K I J)))
              (GA.dimE A₃.lab (P.K I' J \ P.K I J)) ee') →
            Function.Injective (fun Z : pointH ℤ (P.reg I J (q, p.2))
                (GA.regDim A₁ I + GA.regDim A₂ J) =>
              pointCrossBilinear ℤ l (P.reg I J (q, p.2)) y0
                (GA.regDim A₁ I + GA.regDim A₂ J) (GA.dimE A₁.lab (I' \ I)) Z θ') := by
          intro y0 hy θ' h
          subst hy
          exact inj_of_generator ℤ l _ _ _ _ _ _ hnK.symm hm₃.symm hb _ θ' h hbij'
        refine key (ψc t) (by rw [hψc, ht0, hψ0]) θ (hθ.trans ?_)
        rw [hψc]
  -- the two directions
  have src : ∀ p : A₁.Regular I' × A₂.Regular J, p.1 ∈ interior Ku₁.1 → p.1 ∈ c.chart.source :=
    fun p hp => (hKu₁ p.1 (interior_subset hp)).1
  have nb : ∀ᶠ p in 𝓝 (z, y'), p.1 ∈ interior Ku₁.1 ∧ P.reg I' J p ∈ interior Ku₃.1 ∧
      p.2 ∈ interior K₂.1 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact (continuous_fst.tendsto (z, y')).eventually (isOpen_interior.mem_nhds hz₁)
    · exact ((P.reg I' J).continuous.tendsto (z, y')).eventually (isOpen_interior.mem_nhds hz₃)
    · exact (continuous_snd.tendsto (z, y')).eventually (isOpen_interior.mem_nhds h₂)
  constructor
  · intro H'
    have HU := H' Ku₁ hz₁ cu₁ s₁ K₂ h₂ cy₂ r₂ Ku₃ hz₃ cu₃ s₃
    refine germProd_of_cycles l (P.prodC I J) y y' _ _ _ _ h₁ cy₁ r₁ h₂ cy₂ r₂ h₃ cy₃ r₃ ?_
    have h0t : (y, (0 : GA.E A₁.lab (I' \ I))) ∈ c.chart.target := by
      rw [← hcz]
      exact c.chart.map_source c.atSource
    have hsymm : c.chart.symm (y, 0) = z := by
      rw [← hcz]
      exact c.chart.left_inv c.atSource
    have hin : Filter.Tendsto (fun p' : A₁.Regular I × A₂.Regular J =>
        (p'.1, (0 : GA.E A₁.lab (I' \ I)))) (𝓝 (y, y')) (𝓝 (y, 0)) :=
      (continuous_fst.prod_mk continuous_const).tendsto (y, y')
    have hg1 : Filter.Tendsto (fun p' : A₁.Regular I × A₂.Regular J =>
        c.chart.symm (p'.1, 0)) (𝓝 (y, y')) (𝓝 z) := by
      have := (c.chart.continuousAt_symm h0t).tendsto.comp hin
      rw [hsymm] at this
      exact this
    have hg : Filter.Tendsto (fun p' : A₁.Regular I × A₂.Regular J =>
        (c.chart.symm (p'.1, 0), p'.2)) (𝓝 (y, y')) (𝓝 (z, y')) :=
      hg1.prod_mk_nhds (continuous_snd.tendsto (y, y'))
    have htg : ∀ᶠ p' in 𝓝 (y, y'), (p'.1, (0 : GA.E A₁.lab (I' \ I))) ∈ c.chart.target :=
      hin.eventually (c.chart.open_target.mem_nhds h0t)
    filter_upwards [hg.eventually HU, hg.eventually nb, htg] with p' hU hn ht
    obtain ⟨q, s⟩ := p'
    dsimp only at hU hn ht ⊢
    intro m₁ m₂ m₃ b₁ b₂ b₃ a₁ a₂ a₃ ha₁ ha₂ ha₃
    obtain ⟨z', hz'⟩ : ∃ z', c.chart.symm (q, 0) = z' := ⟨_, rfl⟩
    rw [hz'] at hU hn
    have hct : c.chart z' = (q, 0) := by
      rw [← hz']
      exact c.chart.right_inv ht
    have hs := src (z', s) hn.1
    have b1u : z'.val ∉ A₁.charts.bd I' := by
      rw [c.boundary z' hs, hct]
      exact b₁
    have b3u : (P.reg I' J (z', s)).val ∉ A₃.charts.bd (P.K I' J) := by
      rw [P.reg_bd]
      exact not_or.mpr ⟨b1u, b₂⟩
    obtain ⟨A1, hA1⟩ := exists_value cu₁ z' (interior_subset hn.1)
    obtain ⟨A3, hA3⟩ := exists_value cu₃ (P.reg I' J (z', s)) (interior_subset hn.2.1)
    have R := pt (z', s) (interior_subset hn.1) (interior_subset hn.2.1) q 0 hct b1u b₂ b3u b₁
      b₃ m₁ m₃ A1 a₂ A3 a₁ a₃ hA1 hA3 ha₁ ha₃
    exact R.2 rfl (hU (interior_subset hn.1) m₂ (interior_subset hn.2.1) b1u b₂ b3u A1 a₂ A3
      hA1 ha₂ hA3)
  · intro H
    have HL := H K₁ h₁ cy₁ r₁ K₂ h₂ cy₂ r₂ K₃ h₃ cy₃ r₃
    refine germProd_of_cycles l (P.prodC I' J) z y' _ _ _ _ hz₁ cu₁ s₁ h₂ cy₂ r₂ hz₃ cu₃ s₃ ?_
    have hg1 : Filter.Tendsto (fun p : A₁.Regular I' × A₂.Regular J => (c.chart p.1).1)
        (𝓝 (z, y')) (𝓝 y) := by
      have h1 := (c.chart.continuousAt c.atSource).tendsto.comp
        (continuous_fst.tendsto (z, y') : Filter.Tendsto Prod.fst
          (𝓝 (z, y')) (𝓝 z))
      rw [hcz] at h1
      exact (continuous_fst.tendsto (y, (0 : GA.E A₁.lab (I' \ I)))).comp h1
    have hg : Filter.Tendsto (fun p : A₁.Regular I' × A₂.Regular J => ((c.chart p.1).1, p.2))
        (𝓝 (z, y')) (𝓝 (y, y')) :=
      hg1.prod_mk_nhds (continuous_snd.tendsto (z, y'))
    filter_upwards [hg.eventually HL, nb] with p hL hn
    intro m₁ m₂ m₃ b₁ b₂ b₃ a₁ a₂ a₃ ha₁ ha₂ ha₃
    obtain ⟨q, t, hqt⟩ : ∃ q t, c.chart p.1 = (q, t) := ⟨_, _, rfl⟩
    have e : (c.chart p.1).1 = q := by rw [hqt]
    rw [e] at hL
    have hs := src p hn.1
    have bq : q.val ∉ A₁.charts.bd I := by
      rw [c.boundary p.1 hs, hqt] at b₁
      exact b₁
    have bγ : (P.reg I J (q, p.2)).val ∉ A₃.charts.bd (P.K I J) := by
      rw [P.reg_bd]
      exact not_or.mpr ⟨bq, b₂⟩
    have mq : q ∈ K₁.1 := by
      have := (hKu₁ p.1 m₁).2.1
      rw [hqt] at this
      exact this
    have mr : P.reg I J (q, p.2) ∈ K₃.1 := by
      have := (hKu₃ (P.reg I' J p) m₃).2.1
      rw [hch p, hqt] at this
      exact this
    obtain ⟨aα, haα⟩ := exists_value cy₁ q mq
    obtain ⟨aγ, haγ⟩ := exists_value cy₃ (P.reg I J (q, p.2)) mr
    have R := pt p m₁ m₃ q t hqt b₁ b₂ b₃ bq bγ mq mr a₁ a₂ a₃ aα aγ ha₁ ha₃ haα haγ
    exact R.1 (hL mq m₂ mr bq b₂ bγ aα a₂ aγ haα ha₂ haγ)

include he₂ he₃ in
/-- Enlarging the right chart does not change the germ relation. -/
theorem germ_right {I : Finset ι₁} {J J' : Finset ι₂} (hJ : J ⊆ J')
    (y : A₁.Regular I) (y' : A₂.Regular J) (z' : A₂.Regular J')
    (pf : GA.Foot A₂.transitions J J' z'.val y'.val)
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (φ' : C(GA.E A₁.lab I × GA.E A₂.lab J', GA.E A₃.lab (P.K I J')))
    (hφ' : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J' φ')
    (footz : GA.Foot A₂.transitions ∅ J' z'.val (A₂.base x₂))
    (footy : GA.Foot A₁.transitions ∅ I y.val (A₁.base x₁))
    (foot₃' : GA.Foot A₃.transitions ∅ (P.K I J') (P.reg I J' (y, z')).val (A₃.base x₃))
    (footy' : GA.Foot A₂.transitions ∅ J y'.val (A₂.base x₂))
    (foot₃ : GA.Foot A₃.transitions ∅ (P.K I J) (P.reg I J (y, y')).val (A₃.base x₃)) :
    ∃ Φ : GA.ObsLine A₂.lab J ℤ → GA.ObsLine A₂.lab J' ℤ, Function.Surjective Φ ∧
      ∀ (w : GA.ObsLine A₁.lab I ℤ) (w' : GA.ObsLine A₂.lab J ℤ)
        (W : GA.ObsLine A₃.lab (P.K I J) ℤ) (W' : GA.ObsLine A₃.lab (P.K I J') ℤ),
        PushesTo φ (0, 0) 0
          (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I)
            (GA.dimE A₂.lab J) w w') (m := GA.dimE A₃.lab (P.K I J)) W →
        PushesTo φ' (0, 0) 0
          (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J') (GA.dimE A₁.lab I)
            (GA.dimE A₂.lab J') w (Φ w')) (m := GA.dimE A₃.lab (P.K I J')) W' →
        (GermProd l (P.prodC I J') y z' (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂))
            (e₁ I x₁ y footy v₁ w) (e₂ J' x₂ z' footz v₂ (Φ w'))
            (e₃ (P.K I J') x₃ (P.reg I J' (y, z')) foot₃' v₃ W') ↔
          GermProd l (P.prodC I J) y y' (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂))
            (e₁ I x₁ y footy v₁ w) (e₂ J x₂ y' footy' v₂ w')
            (e₃ (P.K I J) x₃ (P.reg I J (y, y')) foot₃ v₃ W)) := by
  obtain ⟨u₂, ex₂, val₂⟩ := value_extW ℤ he₂
  obtain ⟨u₃, ex₃, val₃⟩ := value_extW ℤ he₃
  obtain ⟨c⟩ := ex₂ J J' hJ y' z' pf
  obtain ⟨ψ, hψ, hψ0⟩ := P.exists_compl_right I J J'
  obtain ⟨hpf₃, c₃, hsrc, hch⟩ := P.exists_model_right hJ y y' z' pf c ψ hψ hψ0
  have hK : P.K I J ⊆ P.K I J' := P.K_mono (Finset.Subset.refl I) hJ
  have hsum : GA.dimE A₂.lab J' = GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J) :=
    GA.NormalProduct.sum_dim A₂.lab hJ
  have hsum₃ : GA.dimE A₃.lab (P.K I J') =
      GA.dimE A₃.lab (P.K I J) + GA.dimE A₃.lab (P.K I J' \ P.K I J) :=
    GA.NormalProduct.sum_dim A₃.lab hK
  have hm₃ : GA.dimE A₃.lab (P.K I J' \ P.K I J) = GA.dimE A₂.lab (J' \ J) := by
    have a := hsum₃
    rw [P.dimE_K, P.dimE_K] at a
    omega
  have hn₂ : GA.regDim A₂ J' = GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J) := by
    have h0 := (A₂.regular_dimension J y'.val y'.property).1
    unfold GA.regDim
    omega
  have hnK : GA.regDim A₃ (P.K I J) = GA.regDim A₁ I + GA.regDim A₂ J := P.regDim_eq I J y y'
  have hnK' : GA.regDim A₃ (P.K I J') =
      GA.regDim A₃ (P.K I J) + GA.dimE A₃.lab (P.K I J' \ P.K I J) := by
    have h0 := (A₃.regular_dimension (P.K I J) (P.reg I J (y, y')).val
      (P.reg I J (y, y')).property).1
    unfold GA.regDim
    omega
  have hcz : c.chart z' = (y', 0) := c.atPoint
  obtain ⟨Uq, Vq, hUq, hVq, hyU, h0V, hsub⟩ := isOpen_prod_iff.mp c.chart.open_target y' 0
    (by rw [← hcz]; exact c.chart.map_source c.atSource)
  obtain ⟨U3, V3, hU3, hV3, hy3, h03, hsub3⟩ := isOpen_prod_iff.mp c₃.chart.open_target
    (P.reg I J (y, y')) 0 (by rw [← c₃.atPoint]; exact c₃.chart.map_source c₃.atSource)
  obtain ⟨D, hDc, h0D, hDV, ee, heD, he0, hbij⟩ := exists_normal_cycle ℤ A₂.lab (J' \ J)
    (Vq ∩ ψ ⁻¹' V3) (hVq.inter (hV3.preimage ψ.continuous))
    ⟨h0V, by rw [Set.mem_preimage, hψ0]; exact h03⟩
  obtain ⟨ee', heD', he0', hbij', htr⟩ := transfer_normal_cycle ℤ ψ hψ0 (GA.dimE A₂.lab (J' \ J))
    (GA.dimE A₃.lab (P.K I J' \ P.K I J)) hm₃.symm 1 (one_mul 1) D ee heD he0 hbij
  obtain ⟨ψc, hψc⟩ : ∃ ψc : C(GA.E A₂.lab (J' \ J), GA.E A₃.lab (P.K I J' \ P.K I J)),
      ∀ t, ψc t = ψ t := ⟨⟨ψ, ψ.continuous⟩, fun _ => rfl⟩
  have ψinj : Function.Injective ψc := fun a b h => ψ.injective (by rw [← hψc, ← hψc, h])
  refine ⟨extW ℤ u₂.toNormalProductLaws J J' hJ
      (cl ℤ ({0}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee),
    extW_surj ℤ _ _ _ hJ _ hbij, fun w w' W W' hW hW' => ?_⟩
  have hWW : W' = extW ℤ u₃.toNormalProductLaws (P.K I J) (P.K I J') hK
      (cl ℤ ({0}ᶜ : Set (GA.E A₃.lab (P.K I J' \ P.K I J)))
        (GA.dimE A₃.lab (P.K I J' \ P.K I J)) ee') W := by
    refine eq_extW ℤ _ _ _ hK _ W W' ?_
    have hφ0 : φ (0, 0) = 0 := hφ.2.1
    have hφ'0 : φ' (0, 0) = 0 := hφ'.2.1
    have hφm : Set.MapsTo φ {((0 : GA.E A₁.lab I), (0 : GA.E A₂.lab J))}ᶜ {0}ᶜ :=
      fun p hp h => hp (hφ.1 (h.trans hφ0.symm))
    have hφ'm : Set.MapsTo φ' {((0 : GA.E A₁.lab I), (0 : GA.E A₂.lab J'))}ᶜ {0}ᶜ :=
      fun p hp h => hp (hφ'.1 (h.trans hφ'0.symm))
    have hψ00 : ψc 0 = 0 := by rw [hψc, hψ0]
    have hψm : Set.MapsTo ψc {(0 : GA.E A₂.lab (J' \ J))}ᶜ {0}ᶜ :=
      fun p hp h => hp (ψinj (h.trans hψ00.symm))
    have hz₂ : (GA.NormalProduct.coordinates A₂.lab hJ) 0 = (0, 0) :=
      GA.NormalProduct.coordinates_zero A₂.lab hJ
    have hz₃ : (GA.NormalProduct.coordinates A₃.lab hK) 0 = (0, 0) :=
      GA.NormalProduct.coordinates_zero A₃.lab hK
    have hk₂ : Set.MapsTo (⟨GA.NormalProduct.coordinates A₂.lab hJ,
        (GA.NormalProduct.coordinates A₂.lab hJ).continuous⟩ :
        C(GA.E A₂.lab J', GA.E A₂.lab J × GA.E A₂.lab (J' \ J))) {0}ᶜ {(0, 0)}ᶜ :=
      fun p hp h => hp ((GA.NormalProduct.coordinates A₂.lab hJ).injective (h.trans hz₂.symm))
    have hk₃ : Set.MapsTo (⟨GA.NormalProduct.coordinates A₃.lab hK,
        (GA.NormalProduct.coordinates A₃.lab hK).continuous⟩ :
        C(GA.E A₃.lab (P.K I J'), GA.E A₃.lab (P.K I J) × GA.E A₃.lab (P.K I J' \ P.K I J)))
        {0}ᶜ {(0, 0)}ᶜ :=
      fun p hp h => hp ((GA.NormalProduct.coordinates A₃.lab hK).injective (h.trans hz₃.symm))
    obtain ⟨Φw, hΦw⟩ : ∃ Φw : pointH ℤ (0 : GA.E A₂.lab J')
        (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J)),
        HEq Φw (extW ℤ u₂.toNormalProductLaws J J' hJ
          (cl ℤ ({0}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee) w') := by
      rw [← hsum]
      exact ⟨_, HEq.rfl⟩
    have hA : HEq (pointMap ℤ (0 : GA.E A₂.lab J') (0, 0)
        (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J)) _ hk₂ Φw)
        (pointCrossBilinear ℤ l (0 : GA.E A₂.lab J) (0 : GA.E A₂.lab (J' \ J))
          (GA.dimE A₂.lab J) (GA.dimE A₂.lab (J' \ J)) w'
          (cl ℤ ({0}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee)) := by
      refine (point_map_heq ℤ _ _ _ hk₂ hsum.symm _ _ hΦw).trans ?_
      refine (point_map_target ℤ _ hz₂.symm _ hk₂
        (fun p hp h => hk₂ hp (h.trans hz₂)) _ _).trans ?_
      exact extW_coords ℤ u₂.toNormalProductLaws J J' hJ _ w'
    have X := obs_exchange_right l (GA.NormalProduct.coordinates A₂.lab hJ)
      (GA.NormalProduct.coordinates A₃.lab hK) φ φ' ψc
      (fun a b t => by
        rw [hψc]
        exact P.coords_right I hJ hK φ hφ φ' hφ' ψ hψ a b t)
      0 0 0 0 0 0 0 hz₂ hφ'm hφm hψm (GA.dimE A₁.lab I) (GA.dimE A₂.lab J)
      (GA.dimE A₂.lab (J' \ J)) w Φw w' _ hk₂ hk₃ hA
    have L1 : HEq (pointHomeomorph ℤ (GA.NormalProduct.coordinates A₃.lab hK) 0
        (GA.dimE A₃.lab (P.K I J')) W')
        (pointMap ℤ (0 : GA.E A₃.lab (P.K I J')) (0, 0)
          (GA.dimE A₁.lab I + (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J))) _ hk₃
          (pointMap ℤ (0, 0) 0
            (GA.dimE A₁.lab I + (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J))) φ' hφ'm
            (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J') (GA.dimE A₁.lab I)
              (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J)) w Φw))) := by
      have hdeg : GA.dimE A₁.lab I + (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J)) =
          GA.dimE A₃.lab (P.K I J') := by
        rw [P.dimE_K, ← hsum]
      have inner : HEq (pointMap ℤ (0, 0) 0
          (GA.dimE A₁.lab I + (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J))) φ' hφ'm
          (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J') (GA.dimE A₁.lab I)
            (GA.dimE A₂.lab J + GA.dimE A₂.lab (J' \ J)) w Φw)) W' :=
        (point_map_heq ℤ _ _ φ' hφ'm (by rw [← hsum]) _ _
          (cross_heq ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J') rfl hsum.symm w w HEq.rfl
            _ _ hΦw)).trans (hW' hφ'm)
      refine HEq.symm ?_
      refine (point_map_heq ℤ _ _ _ hk₃ hdeg _ _ inner).trans ?_
      exact point_map_target ℤ _ hz₃.symm _ hk₃ (fun p hp h => hk₃ hp (h.trans hz₃)) _ _
    refine L1.trans (X.trans (HEq.symm ?_))
    refine cross_heq ℤ u₃.leibniz (0 : GA.E A₃.lab (P.K I J))
      (0 : GA.E A₃.lab (P.K I J' \ P.K I J)) (P.dimE_K I J) hm₃ _ _ (hW hφm).symm _ _ ?_
    have T := htr 0 he0 ψc hψc 0 hψ0 hψm
    exact T.trans (heq_of_eq ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
  obtain ⟨K₁, h₁, cy₁, r₁⟩ := exists_cycle (A := A₁) (I := I) y (e₁ I x₁ y footy v₁ w)
  obtain ⟨K₂, h₂, cy₂, r₂⟩ := exists_cycle (A := A₂) (I := J) y' (e₂ J x₂ y' footy' v₂ w')
  obtain ⟨K₃, h₃, cy₃, r₃⟩ := exists_cycle (A := A₃) (I := P.K I J) (P.reg I J (y, y'))
    (e₃ (P.K I J) x₃ (P.reg I J (y, y')) foot₃ v₃ W)
  obtain ⟨k₂, hk₂c, hyk₂, hk₂s⟩ := exists_compact_nhd_in A₂ J y' (Uq ∩ interior K₂.1)
    (hUq.inter isOpen_interior) ⟨hyU, h₂⟩
  obtain ⟨k₃, hk₃c, hyk₃, hk₃s⟩ := exists_compact_nhd_in A₃ (P.K I J) (P.reg I J (y, y'))
    (U3 ∩ interior K₃.1) (hU3.inter isOpen_interior) ⟨hy3, h₃⟩
  obtain ⟨Ku₂, hz₂, hKu₂, hcr₂⟩ := cross_cycle_all A₂ ℤ u₂.toNormalProductLaws J J' hJ y' z' c K₂
    D hDc h0D ee heD k₂ hk₂c hyk₂ (fun a ha => interior_subset (hk₂s ha).2)
    (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact hsub ⟨(hk₂s ha).1, (hDV hb).1⟩)
  have h0D' : (0 : GA.E A₃.lab (P.K I J' \ P.K I J)) ∈ interior (ψ '' D) := by
    rw [← ψ.image_interior]
    exact ⟨0, h0D, hψ0⟩
  obtain ⟨Ku₃, hz₃, hKu₃, hcr₃⟩ := cross_cycle_all A₃ ℤ u₃.toNormalProductLaws (P.K I J)
    (P.K I J') hK (P.reg I J (y, y')) (P.reg I J' (y, z')) c₃ K₃ (ψ '' D)
    (hDc.image ψ.continuous) h0D' ee' heD' k₃ hk₃c hyk₃
    (fun a ha => interior_subset (hk₃s ha).2)
    (by
      rintro ⟨a, b⟩ ⟨ha, d, hd, rfl⟩
      exact hsub3 ⟨(hk₃s ha).1, (hDV hd).2⟩)
  obtain ⟨cu₂, hval₂, hint₂⟩ := hcr₂ cy₂
  obtain ⟨cu₃, hval₃, hint₃⟩ := hcr₃ cy₃
  have s₂ : cu₂.Represents z' (interior_subset hz₂)
      (e₂ J' x₂ z' footz v₂ (extW ℤ u₂.toNormalProductLaws J J' hJ
        (cl ℤ ({0}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee) w')) := by
    rw [val₂ J J' hJ y' z' x₂ footz pf footy' c v₂ _ w']
    exact hval₂ y' z' pf c rfl (interior_subset hz₂) (interior_subset h₂) _ r₂
  have s₃ : cu₃.Represents (P.reg I J' (y, z')) (interior_subset hz₃)
      (e₃ (P.K I J') x₃ (P.reg I J' (y, z')) foot₃' v₃ W') := by
    rw [hWW, val₃ (P.K I J) (P.K I J') hK (P.reg I J (y, y')) (P.reg I J' (y, z')) x₃ foot₃'
      hpf₃ foot₃ c₃ v₃ _ W]
    exact hval₃ _ _ hpf₃ c₃ rfl (interior_subset hz₃) (interior_subset h₃) _ r₃
  have pt : ∀ (p : A₁.Regular I × A₂.Regular J') (hp2 : p.2 ∈ Ku₂.1)
      (hp3 : P.reg I J' p ∈ Ku₃.1) (q : A₂.Regular J) (t : GA.E A₂.lab (J' \ J)),
      c.chart p.2 = (q, t) → ∀ (b₁ : p.1.val ∉ A₁.charts.bd I) (b₂ : p.2.val ∉ A₂.charts.bd J')
        (b₃ : (P.reg I J' p).val ∉ A₃.charts.bd (P.K I J')) (bq : q.val ∉ A₂.charts.bd J)
        (bγ : (P.reg I J (p.1, q)).val ∉ A₃.charts.bd (P.K I J))
        (mq : q ∈ K₂.1) (mr : P.reg I J (p.1, q) ∈ K₃.1)
        (a₁ : GA.chartLine A₁ I p.1 ℤ) (a₂ : GA.chartLine A₂ J' p.2 ℤ)
        (a₃ : GA.chartLine A₃ (P.K I J') (P.reg I J' p) ℤ) (aβ : GA.chartLine A₂ J q ℤ)
        (aγ : GA.chartLine A₃ (P.K I J) (P.reg I J (p.1, q)) ℤ),
        cu₂.Represents p.2 hp2 a₂ → cu₃.Represents (P.reg I J' p) hp3 a₃ →
        cy₂.Represents q mq aβ → cy₃.Represents (P.reg I J (p.1, q)) mr aγ →
        (PushesTo (P.prodC I J) (p.1, q) (P.prodC I J (p.1, q))
            (pointCrossBilinear ℤ l p.1 q (GA.regDim A₁ I) (GA.regDim A₂ J) (intPart p.1 b₁ a₁)
              (intPart q bq aβ))
            (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J (p.1, q)) bγ aγ) →
          PushesTo (P.prodC I J') p (P.prodC I J' p)
            (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I) (GA.regDim A₂ J')
              (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))
            (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J' p) b₃ a₃)) ∧
        (t = 0 → PushesTo (P.prodC I J') p (P.prodC I J' p)
            (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I) (GA.regDim A₂ J')
              (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))
            (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J' p) b₃ a₃) →
          PushesTo (P.prodC I J) (p.1, q) (P.prodC I J (p.1, q))
            (pointCrossBilinear ℤ l p.1 q (GA.regDim A₁ I) (GA.regDim A₂ J) (intPart p.1 b₁ a₁)
              (intPart q bq aβ))
            (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J (p.1, q)) bγ aγ)) := by
    intro p hp2 hp3 q t hqt b₁ b₂ b₃ bq bγ mq mr a₁ a₂ a₃ aβ aγ ha₂ ha₃ haβ haγ
    obtain ⟨hs2, -, ht⟩ := hKu₂ p.2 hp2
    rw [hqt] at ht
    change t ∈ D at ht
    obtain ⟨hs3, -, -⟩ := hKu₃ _ hp3
    have hch3 : c₃.chart (P.reg I J' p) = (P.reg I J (p.1, q), ψ t) := by
      rw [hch p, hqt]
    obtain ⟨V2, hV2, T2⟩ := cross_at ℤ u₂.toNormalProductLaws J J' hJ y' z' c K₂ Ku₂ ee cy₂ cu₂
      hint₂ hn₂ p.2 hp2 hs2 b₂ q t hqt mq bq aβ haβ
    obtain ⟨V3, hV3', T3⟩ := cross_at ℤ u₃.toNormalProductLaws (P.K I J) (P.K I J') hK
      (P.reg I J (y, y')) (P.reg I J' (y, z')) c₃ K₃ Ku₃ ee' cy₃ cu₃ hint₃ hnK'
      (P.reg I J' p) hp3 hs3 b₃ (P.reg I J (p.1, q)) (ψ t) hch3 mr bγ aγ haγ
    have eV2 : intPart p.2 b₂ a₂ = V2 := by
      rw [represents_unique cu₂ p.2 hp2 a₂ _ ha₂ hV2]
      exact eqToHom_hh _ V2
    have eV3 : intPart (P.reg I J' p) b₃ a₃ = V3 := by
      rw [represents_unique cu₃ (P.reg I J' p) hp3 a₃ _ ha₃ hV3']
      exact eqToHom_hh _ V3
    obtain ⟨V2c, hV2c⟩ : ∃ V : pointH ℤ p.2 (GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J)),
        HEq V V2 := by
      rw [← hn₂]
      exact ⟨_, HEq.rfl⟩
    have hdeg3 : GA.regDim A₃ (P.K I J') = GA.regDim A₁ I + GA.regDim A₂ J +
        GA.dimE A₂.lab (J' \ J) := by
      rw [hnK', hnK, hm₃]
    obtain ⟨V3c, hV3c⟩ : ∃ V : pointH ℤ (P.reg I J' p)
        (GA.regDim A₁ I + GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J)), HEq V V3 := by
      rw [← hdeg3]
      exact ⟨_, HEq.rfl⟩
    obtain ⟨γc, hγc⟩ : ∃ g : pointH ℤ (P.reg I J (p.1, q)) (GA.regDim A₁ I + GA.regDim A₂ J),
        HEq g (intPart (P.reg I J (p.1, q)) bγ aγ) := by
      rw [← hnK]
      exact ⟨_, HEq.rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ : pointH ℤ (ψc t) (GA.dimE A₂.lab (J' \ J)),
        HEq θ (cl ℤ ({ψ t}ᶜ : Set (GA.E A₃.lab (P.K I J' \ P.K I J)))
          (GA.dimE A₃.lab (P.K I J' \ P.K I J)) ee') := by
      rw [hψc, ← hm₃]
      exact ⟨_, HEq.rfl⟩
    have hRt : RelC ℤ ({t}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee :=
      rel_mono (R := ℤ) (show Dᶜ ⊆ ({t}ᶜ : Set (GA.E A₂.lab (J' \ J))) from
        fun x hx h => hx (by rw [Set.mem_singleton_iff.mp h]; exact ht)) heD
    have hg : Set.MapsTo ψc {t}ᶜ {ψc t}ᶜ := fun x hx h => hx (ψinj h)
    have Θ : pointMap ℤ t (ψc t) (GA.dimE A₂.lab (J' \ J)) ψc hg
          (cl ℤ ({t}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee) =
        (1 : ℤ) • θ := by
      have T := htr t hRt ψc hψc (ψc t) (by rw [hψc]) hg
      have T' : HEq (cl ℤ ({ψc t}ᶜ : Set (GA.E A₃.lab (P.K I J' \ P.K I J)))
          (GA.dimE A₃.lab (P.K I J' \ P.K I J)) ee')
          (pointMap ℤ t (ψc t) (GA.dimE A₂.lab (J' \ J)) ψc hg
            (cl ℤ ({t}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee)) :=
        T.trans (heq_of_eq ((int_smul_eq_zsmul _ _ _).trans (one_zsmul _)))
      rw [one_smul]
      refine (eq_of_heq (hθ.trans (HEq.trans ?_ T'))).symm
      rw [hψc]
    have hf : Set.MapsTo (P.prodC I J) {(p.1, q)}ᶜ {P.reg I J (p.1, q)}ᶜ :=
      fun x hx h => hx ((P.reg I J).injective h)
    have hf' : Set.MapsTo (P.prodC I J') {(p.1, p.2)}ᶜ {P.reg I J' (p.1, p.2)}ᶜ :=
      fun x hx h => hx ((P.reg I J').injective h)
    have T2' : HEq (pointTransport ℤ u₂.excision c.chart p.2 hs2
        (GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J)) V2c)
        (pointCrossBilinear ℤ l q t (GA.regDim A₂ J) (GA.dimE A₂.lab (J' \ J)) (intPart q bq aβ)
          (cl ℤ ({t}ᶜ : Set (GA.E A₂.lab (J' \ J))) (GA.dimE A₂.lab (J' \ J)) ee)) :=
      (transport_heq ℤ u₂.excision c.chart p.2 hs2 hn₂.symm _ _ hV2c).trans T2
    have T3' : HEq (pointTransport ℤ u₂.excision c₃.chart (P.reg I J' (p.1, p.2)) hs3
        (GA.regDim A₁ I + GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J)) V3c)
        (pointCrossBilinear ℤ l (P.reg I J (p.1, q)) (ψc t)
          (GA.regDim A₁ I + GA.regDim A₂ J) (GA.dimE A₂.lab (J' \ J)) γc θ) := by
      refine (transport_heq ℤ u₂.excision c₃.chart _ hs3 hdeg3.symm _ _ hV3c).trans
        (T3.trans ?_)
      have key : ∀ (w0 : GA.E A₃.lab (P.K I J' \ P.K I J)) (hw0 : w0 = ψc t)
          (θ0 : pointH ℤ w0 (GA.dimE A₃.lab (P.K I J' \ P.K I J))) (h0 : HEq θ0 θ),
          HEq (pointCrossBilinear ℤ l (P.reg I J (p.1, q)) w0 (GA.regDim A₃ (P.K I J))
              (GA.dimE A₃.lab (P.K I J' \ P.K I J)) (intPart (P.reg I J (p.1, q)) bγ aγ) θ0)
            (pointCrossBilinear ℤ l (P.reg I J (p.1, q)) (ψc t)
              (GA.regDim A₁ I + GA.regDim A₂ J) (GA.dimE A₂.lab (J' \ J)) γc θ) := by
        intro w0 hw0 θ0 h0
        subst hw0
        exact cross_heq ℤ l _ _ hnK hm₃ _ _ hγc.symm _ _ h0
      exact key (ψ t) (hψc t).symm _ hθ.symm
    have CORE := core_right u₂.excision l c.chart c₃.chart (P.prodC I J) (P.prodC I J') ψc
      (fun w u hu => (hsrc (w, u)).mpr hu) (fun u _ w => by
        rw [hψc]
        exact hch (w, u))
      (P.reg I J).injective (P.reg I J').injective ψinj p.2 hs2 p.1 q t hqt
      (GA.regDim A₁ I) (GA.regDim A₂ J) (GA.dimE A₂.lab (J' \ J)) (intPart p.1 b₁ a₁) V2c V3c
      (intPart q bq aβ) γc _ θ 1 (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂)) (one_mul 1)
      T2' T3' hg Θ hf hf' _ rfl
    have UL : HEq (pointMap ℤ (p.1, p.2) (P.reg I J' (p.1, p.2))
        (GA.regDim A₁ I + (GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J))) (P.prodC I J') hf'
        (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I)
          (GA.regDim A₂ J + GA.dimE A₂.lab (J' \ J)) (intPart p.1 b₁ a₁) V2c))
        (pointMap ℤ (p.1, p.2) (P.reg I J' (p.1, p.2)) (GA.regDim A₁ I + GA.regDim A₂ J')
          (P.prodC I J') hf'
          (pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I) (GA.regDim A₂ J')
            (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))) :=
      point_map_heq ℤ _ _ _ hf' (by rw [hn₂]) _ _
        (cross_heq ℤ l p.1 p.2 rfl hn₂.symm _ _ HEq.rfl _ _ (hV2c.trans (heq_of_eq eV2.symm)))
    have UR : HEq ((1 * paritySign ((GA.dimE A₁.lab I : ℤ) * d₂)) • V3c)
        (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • intPart (P.reg I J' p) b₃ a₃) := by
      rw [one_mul, eV3]
      have key : ∀ (n n' : ℕ) (h : n = n') (a : pointH ℤ (P.reg I J' p) n)
          (b : pointH ℤ (P.reg I J' p) n') (hab : HEq a b) (k : ℤ), HEq (k • a) (k • b) := by
        intro n n' h a b hab k
        subst h
        obtain rfl := eq_of_heq hab
        rfl
      exact key _ _ hdeg3.symm _ _ hV3c _
    have LL : ∀ (X : pointH ℤ (P.reg I J (p.1, q)) (GA.regDim A₁ I + GA.regDim A₂ J)),
        HEq X (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) •
          intPart (P.reg I J (p.1, q)) bγ aγ) ↔
        X = paritySign ((GA.dimE A₁.lab I : ℤ) * d₂) • γc := by
      have key : ∀ (n n' : ℕ) (h : n = n') (a : pointH ℤ (P.reg I J (p.1, q)) n)
          (b : pointH ℤ (P.reg I J (p.1, q)) n') (hab : HEq a b) (k : ℤ)
          (X : pointH ℤ (P.reg I J (p.1, q)) n), HEq X (k • b) ↔ X = k • a := by
        intro n n' h a b hab k X
        subst h
        obtain rfl := eq_of_heq hab
        exact heq_iff_eq
      exact fun X => key _ _ hnK.symm γc _ hγc _ X
    refine ⟨fun hlow => ?_, fun ht0 hup => ?_⟩
    · have X := (LL _).mp (hlow hf)
      have U := CORE.1 X
      intro h'
      exact UL.symm.trans (U.trans UR)
    · have U := hup hf'
      have X := CORE.2 ?_ (UL.trans (U.trans UR.symm))
      · intro h'
        exact (LL _).mpr X
      · have hc3 : c₃.chart (P.reg I J' p) = (P.reg I J (p.1, q), 0) := by
          rw [hch3, ht0, hψ0]
        have hzz : (P.reg I J' p).val ∈ GA.extraZero A₃.charts (P.K I J) (P.K I J') := by
          intro a ha
          exact congrFun ((c₃.normal _ hs3).symm.trans (congrArg Prod.snd hc3))
            ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, ha⟩⟩
        have pfoot := c₃.slice _ hs3 hzz
        rw [hc3] at pfoot
        obtain ⟨c', -⟩ := exists_model_at A₃ hK c₃ (P.reg I J (p.1, q)) (P.reg I J' p) hs3 hc3
          pfoot
        have hb := u₃.interior (P.K I J) (P.K I J') hK (P.reg I J (p.1, q)) (P.reg I J' p) pfoot
          c' bγ
        have key : ∀ (y0 : GA.E A₃.lab (P.K I J' \ P.K I J)) (hy : y0 = 0)
            (θ' : pointH ℤ y0 (GA.dimE A₂.lab (J' \ J))),
            HEq θ' (cl ℤ ({y0}ᶜ : Set (GA.E A₃.lab (P.K I J' \ P.K I J)))
              (GA.dimE A₃.lab (P.K I J' \ P.K I J)) ee') →
            Function.Injective (fun Z : pointH ℤ (P.reg I J (p.1, q))
                (GA.regDim A₁ I + GA.regDim A₂ J) =>
              pointCrossBilinear ℤ l (P.reg I J (p.1, q)) y0
                (GA.regDim A₁ I + GA.regDim A₂ J) (GA.dimE A₂.lab (J' \ J)) Z θ') := by
          intro y0 hy θ' h
          subst hy
          exact inj_of_generator ℤ l _ _ _ _ _ _ hnK.symm hm₃.symm hb _ θ' h hbij'
        refine key (ψc t) (by rw [hψc, ht0, hψ0]) θ (hθ.trans ?_)
        rw [hψc]
  have src : ∀ p : A₁.Regular I × A₂.Regular J', p.2 ∈ interior Ku₂.1 → p.2 ∈ c.chart.source :=
    fun p hp => (hKu₂ p.2 (interior_subset hp)).1
  have nb : ∀ᶠ p in 𝓝 (y, z'), p.2 ∈ interior Ku₂.1 ∧ P.reg I J' p ∈ interior Ku₃.1 ∧
      p.1 ∈ interior K₁.1 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact (continuous_snd.tendsto (y, z')).eventually (isOpen_interior.mem_nhds hz₂)
    · exact ((P.reg I J').continuous.tendsto (y, z')).eventually (isOpen_interior.mem_nhds hz₃)
    · exact (continuous_fst.tendsto (y, z')).eventually (isOpen_interior.mem_nhds h₁)
  constructor
  · intro H'
    have HU := H' K₁ h₁ cy₁ r₁ Ku₂ hz₂ cu₂ s₂ Ku₃ hz₃ cu₃ s₃
    refine germProd_of_cycles l (P.prodC I J) y y' _ _ _ _ h₁ cy₁ r₁ h₂ cy₂ r₂ h₃ cy₃ r₃ ?_
    have h0t : (y', (0 : GA.E A₂.lab (J' \ J))) ∈ c.chart.target := by
      rw [← hcz]
      exact c.chart.map_source c.atSource
    have hsymm : c.chart.symm (y', 0) = z' := by
      rw [← hcz]
      exact c.chart.left_inv c.atSource
    have hin : Filter.Tendsto (fun p' : A₁.Regular I × A₂.Regular J =>
        (p'.2, (0 : GA.E A₂.lab (J' \ J)))) (𝓝 (y, y')) (𝓝 (y', 0)) :=
      (continuous_snd.prod_mk continuous_const).tendsto (y, y')
    have hg1 : Filter.Tendsto (fun p' : A₁.Regular I × A₂.Regular J =>
        c.chart.symm (p'.2, 0)) (𝓝 (y, y')) (𝓝 z') := by
      have := (c.chart.continuousAt_symm h0t).tendsto.comp hin
      rw [hsymm] at this
      exact this
    have hg : Filter.Tendsto (fun p' : A₁.Regular I × A₂.Regular J =>
        (p'.1, c.chart.symm (p'.2, 0))) (𝓝 (y, y')) (𝓝 (y, z')) :=
      (continuous_fst.tendsto (y, y')).prod_mk_nhds hg1
    have htg : ∀ᶠ p' in 𝓝 (y, y'), (p'.2, (0 : GA.E A₂.lab (J' \ J))) ∈ c.chart.target :=
      hin.eventually (c.chart.open_target.mem_nhds h0t)
    filter_upwards [hg.eventually HU, hg.eventually nb, htg] with p' hU hn ht
    obtain ⟨r, q⟩ := p'
    dsimp only at hU hn ht ⊢
    intro m₁ m₂ m₃ b₁ b₂ b₃ a₁ a₂ a₃ ha₁ ha₂ ha₃
    obtain ⟨z0, hz0⟩ : ∃ z0, c.chart.symm (q, 0) = z0 := ⟨_, rfl⟩
    rw [hz0] at hU hn
    have hct : c.chart z0 = (q, 0) := by
      rw [← hz0]
      exact c.chart.right_inv ht
    have hs := src (r, z0) hn.1
    have b2u : z0.val ∉ A₂.charts.bd J' := by
      rw [c.boundary z0 hs, hct]
      exact b₂
    have b3u : (P.reg I J' (r, z0)).val ∉ A₃.charts.bd (P.K I J') := by
      rw [P.reg_bd]
      exact not_or.mpr ⟨b₁, b2u⟩
    obtain ⟨A2, hA2⟩ := exists_value cu₂ z0 (interior_subset hn.1)
    obtain ⟨A3, hA3⟩ := exists_value cu₃ (P.reg I J' (r, z0)) (interior_subset hn.2.1)
    have R := pt (r, z0) (interior_subset hn.1) (interior_subset hn.2.1) q 0 hct b₁ b2u b3u b₂
      b₃ m₂ m₃ a₁ A2 A3 a₂ a₃ hA2 hA3 ha₂ ha₃
    exact R.2 rfl (hU m₁ (interior_subset hn.1) (interior_subset hn.2.1) b₁ b2u b3u a₁ A2 A3
      ha₁ hA2 hA3)
  · intro H
    have HL := H K₁ h₁ cy₁ r₁ K₂ h₂ cy₂ r₂ K₃ h₃ cy₃ r₃
    refine germProd_of_cycles l (P.prodC I J') y z' _ _ _ _ h₁ cy₁ r₁ hz₂ cu₂ s₂ hz₃ cu₃ s₃ ?_
    have hg1 : Filter.Tendsto (fun p : A₁.Regular I × A₂.Regular J' => (c.chart p.2).1)
        (𝓝 (y, z')) (𝓝 y') := by
      have h1 := (c.chart.continuousAt c.atSource).tendsto.comp
        (continuous_snd.tendsto (y, z') : Filter.Tendsto Prod.snd
          (𝓝 (y, z')) (𝓝 z'))
      rw [hcz] at h1
      exact (continuous_fst.tendsto (y', (0 : GA.E A₂.lab (J' \ J)))).comp h1
    have hg : Filter.Tendsto (fun p : A₁.Regular I × A₂.Regular J' => (p.1, (c.chart p.2).1))
        (𝓝 (y, z')) (𝓝 (y, y')) :=
      (continuous_fst.tendsto (y, z')).prod_mk_nhds hg1
    filter_upwards [hg.eventually HL, nb] with p hL hn
    intro m₁ m₂ m₃ b₁ b₂ b₃ a₁ a₂ a₃ ha₁ ha₂ ha₃
    obtain ⟨q, t, hqt⟩ : ∃ q t, c.chart p.2 = (q, t) := ⟨_, _, rfl⟩
    have e : (c.chart p.2).1 = q := by rw [hqt]
    rw [e] at hL
    have hs := src p hn.1
    have bq : q.val ∉ A₂.charts.bd J := by
      rw [c.boundary p.2 hs, hqt] at b₂
      exact b₂
    have bγ : (P.reg I J (p.1, q)).val ∉ A₃.charts.bd (P.K I J) := by
      rw [P.reg_bd]
      exact not_or.mpr ⟨b₁, bq⟩
    have mq : q ∈ K₂.1 := by
      have := (hKu₂ p.2 m₂).2.1
      rw [hqt] at this
      exact this
    have mr : P.reg I J (p.1, q) ∈ K₃.1 := by
      have := (hKu₃ (P.reg I J' p) m₃).2.1
      rw [hch p, hqt] at this
      exact this
    obtain ⟨aβ, haβ⟩ := exists_value cy₂ q mq
    obtain ⟨aγ, haγ⟩ := exists_value cy₃ (P.reg I J (p.1, q)) mr
    have R := pt p m₂ m₃ q t hqt b₁ b₂ b₃ bq bγ mq mr a₁ a₂ a₃ aβ aγ ha₂ ha₃ haβ haγ
    exact R.1 (hL m₁ mq mr b₁ bq bγ a₁ aβ aγ ha₁ haβ haγ)

/-- The product germ relation on the pair of charts `(I, J)` at the chart points `y`, `y'`. -/
def PV (I : Finset ι₁) (J : Finset ι₂) (y : A₁.Regular I) (y' : A₂.Regular J) : Prop :=
  ∀ (foot : GA.Foot A₁.transitions ∅ I y.val (A₁.base x₁))
    (foot' : GA.Foot A₂.transitions ∅ J y'.val (A₂.base x₂))
    (foot₃ : GA.Foot A₃.transitions ∅ (P.K I J) (P.reg I J (y, y')).val (A₃.base x₃))
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (_ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (w : GA.ObsLine A₁.lab I ℤ) (w' : GA.ObsLine A₂.lab J ℤ)
    (W : GA.ObsLine A₃.lab (P.K I J) ℤ),
    PushesTo φ (0, 0) 0
      (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I)
        (GA.dimE A₂.lab J) w w') (m := GA.dimE A₃.lab (P.K I J)) W →
    GermProd l (P.prodC I J) y y' (paritySign ((GA.dimE A₁.lab I : ℤ) * d₂))
      (e₁ I x₁ y foot v₁ w) (e₂ J x₂ y' foot' v₂ w')
      (e₃ (P.K I J) x₃ (P.reg I J (y, y')) foot₃ v₃ W)

theorem ProdCtx.exists_push_cross (I : Finset ι₁) (J : Finset ι₂)
    (φ : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₃.lab (P.K I J)))
    (hφ : ObsMatchesProd A₁.lab A₂.lab A₃.lab P.f I J φ)
    (w : GA.ObsLine A₁.lab I ℤ) (w' : GA.ObsLine A₂.lab J ℤ) :
    ∃ W : GA.ObsLine A₃.lab (P.K I J) ℤ, PushesTo φ (0, 0) 0
      (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I)
        (GA.dimE A₂.lab J) w w') (m := GA.dimE A₃.lab (P.K I J)) W :=
  exists_pushes φ (0, 0) 0 (P.dimE_K I J).symm
    (fun _ hp h => hp (hφ.1 (h.trans hφ.2.1.symm))) _

theorem ProdCtx.foot_left {I I' : Finset ι₁} {J : Finset ι₂}
    (y : A₁.Regular I) (z : A₁.Regular I') (y' : A₂.Regular J)
    (pf : GA.Foot A₁.transitions I I' z.val y.val) :
    GA.Foot A₃.transitions (P.K I J) (P.K I' J) (P.reg I' J (z, y')).val
      (P.reg I J (y, y')).val :=
  (P.foot_iff I I' J J (z.val, y'.val) (y.val, y'.val)).mp
    ⟨pf, (A₂.compatible.1 J _ _).2 rfl⟩

theorem ProdCtx.foot_right {I : Finset ι₁} {J J' : Finset ι₂}
    (y : A₁.Regular I) (y' : A₂.Regular J) (z' : A₂.Regular J')
    (pf : GA.Foot A₂.transitions J J' z'.val y'.val) :
    GA.Foot A₃.transitions (P.K I J) (P.K I J') (P.reg I J' (y, z')).val
      (P.reg I J (y, y')).val :=
  (P.foot_iff I I J J' (y.val, z'.val) (y.val, y'.val)).mp
    ⟨(A₁.compatible.1 I _ _).2 rfl, pf⟩

include he₁ he₃ in
theorem PV_ext_left {I I' : Finset ι₁} {J : Finset ι₂} (hI : I ⊆ I')
    (y : A₁.Regular I) (z : A₁.Regular I') (y' : A₂.Regular J)
    (pf : GA.Foot A₁.transitions I I' z.val y.val)
    (H : PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J y y') :
    PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I' J z y' := by
  intro footz footy' foot₃' φ' hφ' w1 w' W' hW'
  have footy := GA.orientationFoot hI pf footz
  have foot₃ := GA.orientationFoot (P.K_mono hI (Finset.Subset.refl J))
    (P.foot_left y z y' pf) foot₃'
  obtain ⟨φ, hφ⟩ := P.exists_obsC I J
  obtain ⟨Φ, hΦs, hΦ⟩ := germ_left P he₁ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l hI y z y' pf φ hφ φ' hφ'
    footz footy' foot₃' footy foot₃
  obtain ⟨w, rfl⟩ := hΦs w1
  obtain ⟨W, hW⟩ := P.exists_push_cross l I J φ hφ w w'
  exact (hΦ w w' W W' hW hW').mpr (H footy footy' foot₃ φ hφ w w' W hW)

include he₁ he₃ in
theorem PV_res_left {I I' : Finset ι₁} {J : Finset ι₂} (hI : I ⊆ I')
    (y : A₁.Regular I) (z : A₁.Regular I') (y' : A₂.Regular J)
    (pf : GA.Foot A₁.transitions I I' z.val y.val)
    (H : PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I' J z y') :
    PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J y y' := by
  intro footy footy' foot₃ φ hφ w w' W hW
  have footz := (A₁.compatible.2.1 ∅ I I' (Finset.empty_subset I) hI z.val (A₁.base x₁)).mpr
    ⟨y.val, pf, footy⟩
  have foot₃' := (A₃.compatible.2.1 ∅ (P.K I J) (P.K I' J) (Finset.empty_subset _)
    (P.K_mono hI (Finset.Subset.refl J)) (P.reg I' J (z, y')).val (A₃.base x₃)).mpr
    ⟨(P.reg I J (y, y')).val, P.foot_left y z y' pf, foot₃⟩
  obtain ⟨φ', hφ'⟩ := P.exists_obsC I' J
  obtain ⟨Φ, -, hΦ⟩ := germ_left P he₁ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l hI y z y' pf φ hφ φ' hφ'
    footz footy' foot₃' footy foot₃
  obtain ⟨W', hW'⟩ := P.exists_push_cross l I' J φ' hφ' (Φ w) w'
  exact (hΦ w w' W W' hW hW').mp (H footz footy' foot₃' φ' hφ' (Φ w) w' W' hW')

include he₂ he₃ in
theorem PV_ext_right {I : Finset ι₁} {J J' : Finset ι₂} (hJ : J ⊆ J')
    (y : A₁.Regular I) (y' : A₂.Regular J) (z' : A₂.Regular J')
    (pf : GA.Foot A₂.transitions J J' z'.val y'.val)
    (H : PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J y y') :
    PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J' y z' := by
  intro footy footz foot₃' φ' hφ' w w1 W' hW'
  have footy' := GA.orientationFoot hJ pf footz
  have foot₃ := GA.orientationFoot (P.K_mono (Finset.Subset.refl I) hJ)
    (P.foot_right y y' z' pf) foot₃'
  obtain ⟨φ, hφ⟩ := P.exists_obsC I J
  obtain ⟨Φ, hΦs, hΦ⟩ := germ_right P he₂ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l hJ y y' z' pf φ hφ φ' hφ'
    footz footy foot₃' footy' foot₃
  obtain ⟨w', rfl⟩ := hΦs w1
  obtain ⟨W, hW⟩ := P.exists_push_cross l I J φ hφ w w'
  exact (hΦ w w' W W' hW hW').mpr (H footy footy' foot₃ φ hφ w w' W hW)

include he₂ he₃ in
theorem PV_res_right {I : Finset ι₁} {J J' : Finset ι₂} (hJ : J ⊆ J')
    (y : A₁.Regular I) (y' : A₂.Regular J) (z' : A₂.Regular J')
    (pf : GA.Foot A₂.transitions J J' z'.val y'.val)
    (H : PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J' y z') :
    PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J y y' := by
  intro footy footy' foot₃ φ hφ w w' W hW
  have footz := (A₂.compatible.2.1 ∅ J J' (Finset.empty_subset J) hJ z'.val (A₂.base x₂)).mpr
    ⟨y'.val, pf, footy'⟩
  have foot₃' := (A₃.compatible.2.1 ∅ (P.K I J) (P.K I J') (Finset.empty_subset _)
    (P.K_mono (Finset.Subset.refl I) hJ) (P.reg I J' (y, z')).val (A₃.base x₃)).mpr
    ⟨(P.reg I J (y, y')).val, P.foot_right y y' z' pf, foot₃⟩
  obtain ⟨φ', hφ'⟩ := P.exists_obsC I J'
  obtain ⟨Φ, -, hΦ⟩ := germ_right P he₂ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l hJ y y' z' pf φ hφ φ' hφ'
    footz footy foot₃' footy' foot₃
  obtain ⟨W', hW'⟩ := P.exists_push_cross l I J' φ' hφ' w (Φ w')
  exact (hΦ w w' W W' hW hW').mp (H footy footz foot₃' φ' hφ' w (Φ w') W' hW')

include he₁ he₂ he₃ in
/-- The relation is invariant under the chart groups. -/
theorem PV_equiv {I : Finset ι₁} {J : Finset ι₂} (y : A₁.Regular I) (y' : A₂.Regular J)
    (g₁ : GA.Gamma A₁.lab I) (g₂ : GA.Gamma A₂.lab J)
    (H : PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J
      (A₁.regularAct I g₁ y) (A₂.regularAct J g₂ y')) :
    PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J y y' := by
  intro footy footy' foot₃ φ hφ w w' W hW
  obtain ⟨g₃, hg₁, hg₂⟩ := P.exists_gamma I J g₁ g₂
  have hsq : ∀ p : A₁.Regular I × A₂.Regular J,
      P.prodC I J ((actLine A₁ I g₁).chi p.1, (actLine A₂ J g₂).chi p.2) =
        (actLine A₃ (P.K I J) g₃).chi (P.prodC I J p) := fun p =>
    Subtype.ext (P.act_eq I J g₁ g₂ g₃ hg₁ hg₂ p.1.val p.2.val)
  have ept : P.reg I J (A₁.regularAct I g₁ y, A₂.regularAct J g₂ y') =
      A₃.regularAct (P.K I J) g₃ (P.reg I J (y, y')) := hsq (y, y')
  have footgy := GA.footTransport A₁ I y x₁ footy g₁
  have footgy' := GA.footTransport A₂ J y' x₂ footy' g₂
  have foot₃g := GA.footTransport A₃ (P.K I J) (P.reg I J (y, y')) x₃ foot₃ g₃
  have foot₃g' : GA.Foot A₃.transitions ∅ (P.K I J)
      (P.reg I J (A₁.regularAct I g₁ y, A₂.regularAct J g₂ y')).val (A₃.base x₃) := by
    rw [ept]
    exact foot₃g
  have hW' : PushesTo φ (0, 0) 0
      (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I)
        (GA.dimE A₂.lab J) ((GA.obsLineAction A₁.lab I g₁).hom w)
        ((GA.obsLineAction A₂.lab J g₂).hom w')) (m := GA.dimE A₃.lab (P.K I J))
      ((GA.obsLineAction A₃.lab (P.K I J) g₃).hom W) := by
    intro hm
    have hρ : ∀ {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X]
        [T2Space X] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι) (g : GA.Gamma A.lab I),
        GA.rhoMap A.lab I g 0 = 0 := by
      intro ι _ X _ _ _ d A I g
      funext a
      change GA.rhoI A.lab I g 0 a = 0
      rw [GA.rhoI_apply]
      exact map_zero (A.lab.ρ a.val (g a))
    have h1 : Set.MapsTo (GA.rhoMap A₁.lab I g₁) {0}ᶜ {0}ᶜ :=
      GA.rhoMap_mapsTo A₁.lab I g₁
    have h2 : Set.MapsTo (GA.rhoMap A₂.lab J g₂) {0}ᶜ {0}ᶜ :=
      GA.rhoMap_mapsTo A₂.lab J g₂
    have h3 : Set.MapsTo (GA.rhoMap A₃.lab (P.K I J) g₃) {0}ᶜ {0}ᶜ :=
      GA.rhoMap_mapsTo A₃.lab (P.K I J) g₃
    let M : C(GA.E A₁.lab I × GA.E A₂.lab J, GA.E A₁.lab I × GA.E A₂.lab J) :=
      (GA.rhoMap A₁.lab I g₁).prodMap (GA.rhoMap A₂.lab J g₂)
    have hM : Set.MapsTo M {((0 : GA.E A₁.lab I), (0 : GA.E A₂.lab J))}ᶜ {(0, 0)}ᶜ := by
      intro p hp h
      apply hp
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      refine Prod.ext ?_ ?_
      · exact GA.rhoMap_injective A₁.lab I g₁ (a.trans (hρ A₁ I g₁).symm)
      · exact GA.rhoMap_injective A₂.lab J g₂ (b.trans (hρ A₂ J g₂).symm)
    have X := cross_natural ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) 0 0
      (GA.rhoMap A₁.lab I g₁) (GA.rhoMap A₂.lab J g₂) h1 h2 M (fun _ => rfl) hM
      (GA.dimE A₁.lab I) (GA.dimE A₂.lab J) w w'
    change HEq (pointMap ℤ (0, 0) 0 (GA.dimE A₁.lab I + GA.dimE A₂.lab J) φ hm
      (pointCrossBilinear ℤ l (0 : GA.E A₁.lab I) (0 : GA.E A₂.lab J) (GA.dimE A₁.lab I)
        (GA.dimE A₂.lab J) (pointMap ℤ 0 0 (GA.dimE A₁.lab I) (GA.rhoMap A₁.lab I g₁) h1 w)
        (pointMap ℤ 0 0 (GA.dimE A₂.lab J) (GA.rhoMap A₂.lab J g₂) h2 w')))
      (pointMap ℤ 0 0 (GA.dimE A₃.lab (P.K I J)) (GA.rhoMap A₃.lab (P.K I J) g₃) h3 W)
    rw [← X]
    have key : ∀ (n m : ℕ) (hnm : n = m)
        (a : pointH ℤ ((0 : GA.E A₁.lab I), (0 : GA.E A₂.lab J)) n)
        (b : pointH ℤ (0 : GA.E A₃.lab (P.K I J)) m),
        HEq (pointMap ℤ (0, 0) 0 n φ hm a) b →
        HEq (pointMap ℤ (0, 0) 0 n φ hm (pointMap ℤ (0, 0) (0, 0) n M hM a))
          (pointMap ℤ 0 0 m (GA.rhoMap A₃.lab (P.K I J) g₃) h3 b) := by
      intro n m hnm a b hab
      subst hnm
      obtain rfl := eq_of_heq hab
      have hc : Set.MapsTo (φ.comp M) {((0 : GA.E A₁.lab I), (0 : GA.E A₂.lab J))}ᶜ {0}ᶜ :=
        hm.comp hM
      apply heq_of_eq
      rw [point_map_map ℤ (0, 0) (0, 0) 0 M φ hM hm (φ.comp M) (fun _ => rfl) hc,
        point_map_map ℤ (0, 0) 0 0 φ (GA.rhoMap A₃.lab (P.K I J) g₃) hm h3 (φ.comp M)
          (fun p => P.obs_equivariant I J g₁ g₂ g₃ hg₁ hg₂ φ hφ p) hc]
    exact key _ _ (P.dimE_K I J).symm _ W (hW hm)
  have E₁ := he₁.2.1.1 I x₁ y footy g₁ footgy v₁ w
  have E₂ := he₂.2.1.1 J x₂ y' footy' g₂ footgy' v₂ w'
  have E₃ := he₃.2.1.1 (P.K I J) x₃ (P.reg I J (y, y')) foot₃ g₃ foot₃g v₃ W
  have G := H footgy footgy' foot₃g' φ hφ _ _ _ hW'
  refine germProd_transport (actLine A₁ I g₁) (actLine A₂ J g₂) (actLine A₃ (P.K I J) g₃) l
    (P.prodC I J) (P.prodC I J) hsq (P.regDim_eq I J y y').symm y y' _ _ rfl _ _ _
    (e₃ (P.K I J) x₃ (P.reg I J (A₁.regularAct I g₁ y, A₂.regularAct J g₂ y')) foot₃g' v₃
      ((GA.obsLineAction A₃.lab (P.K I J) g₃).hom W)) ?_ ?_
  · have key : ∀ (a b : A₃.Regular (P.K I J)) (hab : a = b)
        (fa : GA.Foot A₃.transitions ∅ (P.K I J) a.val (A₃.base x₃))
        (fb : GA.Foot A₃.transitions ∅ (P.K I J) b.val (A₃.base x₃))
        (W0 : GA.ObsLine A₃.lab (P.K I J) ℤ),
        HEq (e₃ (P.K I J) x₃ a fa v₃ W0) (e₃ (P.K I J) x₃ b fb v₃ W0) := by
      intro a b hab fa fb W0
      subst hab
      rfl
    exact (key _ _ ept foot₃g' foot₃g _).trans (heq_of_eq E₃)
  · change GermProd l (P.prodC I J) (A₁.regularAct I g₁ y) (A₂.regularAct J g₂ y') _
      (GA.chartTransport A₁ ℤ I y g₁ (e₁ I x₁ y footy v₁ w))
      (GA.chartTransport A₂ ℤ J y' g₂ (e₂ J x₂ y' footy' v₂ w')) _
    rw [← E₁, ← E₂]
    exact G

theorem exists_act {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I : Finset ι) (x : X)
    (y1 y2 : A.charts.space I) (f1 : GA.Foot A.transitions ∅ I y1 (A.base x))
    (f2 : GA.Foot A.transitions ∅ I y2 (A.base x)) :
    ∃ g : GA.Gamma A.lab I, A.charts.act I g y1 = y2 := by
  obtain ⟨h1, z1, e1⟩ := f1
  obtain ⟨h2, z2, e2⟩ := f2
  obtain ⟨g, -, hg⟩ := (A.transitions.orbit ∅ I h1 ⟨y1, z1⟩ ⟨y2, z2⟩).mp
    (Subtype.ext (e1.trans e2.symm))
  exact ⟨g, hg⟩

theorem exists_foot_union {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) (I J : Finset ι) (x : X)
    (hI : ∃ w : A.charts.space I, GA.Foot A.transitions ∅ I w (A.base x))
    (hJ : ∃ w : A.charts.space J, GA.Foot A.transitions ∅ J w (A.base x)) :
    ∃ w : A.charts.space (I ∪ J), GA.Foot A.transitions ∅ (I ∪ J) w (A.base x) := by
  have mem : ∀ K : Finset ι, (∃ w : A.charts.space K, GA.Foot A.transitions ∅ K w (A.base x)) →
      A.base x ∈ A.charts.foot ∅ K := by
    rintro K ⟨w, h, z, e⟩
    rw [← e]
    exact (A.transitions.psi ∅ K h ⟨w, z⟩).property
  have hm : A.base x ∈ A.charts.foot ∅ (I ∪ J) := by
    rw [← A.compatible.2.2.2.2.1 ∅ I J (Finset.empty_subset I) (Finset.empty_subset J)]
    exact ⟨mem I hI, mem J hJ⟩
  obtain ⟨⟨z, hz⟩, e⟩ := A.transitions.surj ∅ (I ∪ J) (Finset.empty_subset _) ⟨A.base x, hm⟩
  exact ⟨z, Finset.empty_subset _, hz, congrArg Subtype.val e⟩

theorem exists_lift {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] {d : ℤ} (A : GA.Atlas X ι d) {I U : Finset ι} (h : I ⊆ U) (x : X)
    (y : A.Regular I) (foot : GA.Foot A.transitions ∅ I y.val (A.base x))
    (z : A.Regular U) (fz : GA.Foot A.transitions ∅ U z.val (A.base x)) :
    ∃ g : GA.Gamma A.lab U, GA.Foot A.transitions I U (A.regularAct U g z).val y.val ∧
      GA.Foot A.transitions ∅ U (A.regularAct U g z).val (A.base x) := by
  obtain ⟨y1, p1, f1⟩ :=
    (A.compatible.2.1 ∅ I U (Finset.empty_subset I) h z.val (A.base x)).mp fz
  obtain ⟨g, hg⟩ := exists_act A I x y1 y.val f1 foot
  let g' : GA.Gamma A.lab U := fun k => if hk : k.1 ∈ I then g ⟨k.1, hk⟩ else 1
  have hres : GA.gammaRes A.lab h g' = g := funext fun i => dif_pos i.2
  refine ⟨g', ?_, GA.footTransport A U z x fz g'⟩
  have := GA.Foot.act A.transitions h p1 g'
  have e : A.charts.resAct h g' y1 = y.val := by
    change A.charts.act I (GA.gammaRes A.lab h g') y1 = _
    rw [hres, hg]
  rw [e] at this
  exact this

include he₁ he₂ he₃ in
/-- Chart independence of the product germ relation. -/
theorem PV_transfer (I₀ : Finset ι₁) (J₀ : Finset ι₂) (y₀ : A₁.Regular I₀)
    (y₀' : A₂.Regular J₀) (foot₀ : GA.Foot A₁.transitions ∅ I₀ y₀.val (A₁.base x₁))
    (foot₀' : GA.Foot A₂.transitions ∅ J₀ y₀'.val (A₂.base x₂))
    (H : PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I₀ J₀ y₀ y₀')
    (I : Finset ι₁) (J : Finset ι₂) (y : A₁.Regular I) (y' : A₂.Regular J)
    (foot : GA.Foot A₁.transitions ∅ I y.val (A₁.base x₁))
    (foot' : GA.Foot A₂.transitions ∅ J y'.val (A₂.base x₂)) :
    PV P (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) x₁ x₂ x₃ v₁ v₂ v₃ l I J y y' := by
  obtain ⟨z, pz, fz⟩ := exists_zero_above A₁ I₀ (I₀ ∪ I) Finset.subset_union_left y₀ x₁ foot₀
    (exists_foot_union A₁ I₀ I x₁ ⟨y₀.val, foot₀⟩ ⟨y.val, foot⟩)
  obtain ⟨z', pz', fz'⟩ := exists_zero_above A₂ J₀ (J₀ ∪ J) Finset.subset_union_left y₀' x₂
    foot₀' (exists_foot_union A₂ J₀ J x₂ ⟨y₀'.val, foot₀'⟩ ⟨y'.val, foot'⟩)
  have H1 := PV_ext_right P he₂ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l Finset.subset_union_left z y₀' z' pz'
    (PV_ext_left P he₁ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l Finset.subset_union_left y₀ z y₀' pz H)
  obtain ⟨g, q1, -⟩ := exists_lift A₁ (Finset.subset_union_right (s₁ := I₀)) x₁ y foot z fz
  obtain ⟨g', q2, -⟩ := exists_lift A₂ (Finset.subset_union_right (s₁ := J₀)) x₂ y' foot' z' fz'
  have e1 : A₁.regularAct (I₀ ∪ I) g⁻¹ (A₁.regularAct (I₀ ∪ I) g z) = z := by
    rw [GA.regularAct_mul, inv_mul_cancel, GA.regularAct_one]
  have e2 : A₂.regularAct (J₀ ∪ J) g'⁻¹ (A₂.regularAct (J₀ ∪ J) g' z') = z' := by
    rw [GA.regularAct_mul, inv_mul_cancel, GA.regularAct_one]
  have H2 := PV_equiv P he₁ he₂ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l
    (A₁.regularAct (I₀ ∪ I) g z) (A₂.regularAct (J₀ ∪ J) g' z') g⁻¹ g'⁻¹
    (by rw [e1, e2]; exact H1)
  have H3 := PV_res_left P he₁ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l Finset.subset_union_right y _ _ q1 H2
  exact PV_res_right P he₂ he₃ x₁ x₂ x₃ v₁ v₂ v₃ l Finset.subset_union_right y y' _ q2 H3

end Germ

/-- Chart independence of `IsProdValue`. -/
theorem proved : ProdChartIndependenceStatement := by
  intro c T A B d sA sB x x' z v v' V h l I J y y' foot foot' f finj fform foot₃ φ φm w w' W hW
  obtain ⟨I₀, J₀, y₀, y₀', foot₀, foot₀', f₀, -, f₀form, foot₃₀, φ₀, φ₀m, h₀⟩ := h l
  let P : ProdCtx (c.Atl.atlas A sA).atlas (c.Atl.atlas B sB).atlas
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas :=
    { f := prodIdx c.Atl.index d sA sB
      h := c.Atl.identification.prod d sA sB
      r := _
      restr := c.Atl.identification.prod_isRestrictionOfProd d sA sB
      dim := by
        have h1 := FA.AugmentedCoherence.OddOmega.vdim_prod' d
        have h2 := FA.AugmentedFlow.codim_prodStratum (D := c.F.toFlowCategoryDiagram) d sA sB
        unfold cornerDim
        rw [h1, h2]
        push_cast
        omega }
  have hf : f = P.prodC I J := ContinuousMap.ext fun p => Subtype.ext (fform p)
  have hf₀ : f₀ = P.prodC I₀ J₀ := ContinuousMap.ext fun p => Subtype.ext (f₀form p)
  subst hf hf₀
  have H₀ : PV P (e₁ := c.ω.isOrientation A sA) (e₂ := c.ω.isOrientation B sB)
      (e₃ := c.ω.isOrientation T (prodStratum c.F.X d sA sB)) x x' z v v' V l I₀ J₀ y₀ y₀' := by
    intro a b cc ψ hψ w₀ w₀' W₀ hW₀
    obtain rfl : ψ = φ₀ := P.obs_unique I₀ J₀ ψ φ₀ hψ φ₀m
    exact h₀ w₀ w₀' W₀ hW₀
  exact PV_transfer P (c.ω.orientationCompatible A sA) (c.ω.orientationCompatible B sB)
    (c.ω.orientationCompatible T (prodStratum c.F.X d sA sB)) x x' z v v' V l I₀ J₀ y₀ y₀'
    foot₀ foot₀' H₀ I J y y' foot foot' foot foot' foot₃ φ φm w w' W hW

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

end
