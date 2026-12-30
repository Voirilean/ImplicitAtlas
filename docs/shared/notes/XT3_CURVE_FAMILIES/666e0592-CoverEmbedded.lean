import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverAnnulus
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SheetRestriction

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X}
  {B : Set X} {q : ℂ → X} {d : ℕ}

theorem embedded_cover (hT : ∀ x : B, ∃ T : Trivialization (Fin d) (restricted p B), x ∈ T.baseSet)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) (hq : ContinuousOn q (ringDomain a b))
    (hiq : InjOn q (ringDomain a b)) (hm : MapsTo q (ringDomain a b) B) :
    ∃ (P : Equiv.Perm (Fin d)) (t : Finset (Fin d)) (u : Fin d → ℂ → M),
      (∀ i, ContinuousOn (u i) (rootDomain (degreeAt P i) (ringDomain a b))) ∧
      (∀ i, InjOn (u i) (rootDomain (degreeAt P i) (ringDomain a b))) ∧
      (∀ i z, z ∈ rootDomain (degreeAt P i) (ringDomain a b) →
        p (u i z) = q (z ^ degreeAt P i)) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint
        (u i '' rootDomain (degreeAt P i) (ringDomain a b))
        (u j '' rootDomain (degreeAt P j) (ringDomain a b))) ∧
      p ⁻¹' (q '' ringDomain a b) =
        ⋃ i ∈ t, u i '' rootDomain (degreeAt P i) (ringDomain a b) := by
  classical
  let A := ringDomain a b
  obtain ⟨w,hw⟩ := ring_log_nonempty ha hb
  let f : ℂ → B := fun z => if h : z ∈ A then ⟨q z,hm h⟩ else ⟨_,hm hw⟩
  have he : ∀ z ∈ A, (f z).val = q z := fun z hz => by simp [f,hz]
  have hc : ContinuousOn f A :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr (hq.congr he)
  have hi : InjOn f A := fun x hx y hy h =>
    hiq hx hy ((he x hx).symm.trans ((congrArg Subtype.val h).trans (he y hy)))
  choose T hT using hT
  obtain ⟨P,t,v,hv,hvi,hvp,hvd,hvs⟩ := annular_cover T hT ha hb hc hi
  let u : Fin d → ℂ → M := fun i => Subtype.val ∘ v i
  have hp : ∀ i z, z ∈ rootDomain (degreeAt P i) A → p (u i z) = q (z ^ degreeAt P i) := by
    intro i z hz
    exact (congrArg Subtype.val (hvp i z hz)).trans (he _ hz.2)
  refine ⟨P,t,u,fun i => continuous_subtype_val.comp_continuousOn (hv i),
    fun i _ hx _ hy h => hvi i hx hy (Subtype.ext h),hp,?_,?_⟩
  · intro i hi j hj hne
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw',he'⟩
    exact disjoint_left.mp (hvd i hi j hj hne) ⟨_,hz,rfl⟩ ⟨_,hw',Subtype.ext he'⟩
  apply Subset.antisymm
  · rintro y ⟨z,hz,hzy⟩
    have hy : y ∈ p ⁻¹' B := show p y ∈ B by rw [← hzy];exact hm hz
    have hv' : (⟨y,hy⟩ : ↥(p ⁻¹' B)) ∈ restricted p B ⁻¹' (f '' A) :=
      ⟨z,hz,Subtype.ext ((he z hz).trans hzy)⟩
    rw [hvs] at hv'
    obtain ⟨i,hit,w',hw',he'⟩ := mem_iUnion₂.mp hv'
    exact mem_iUnion₂.mpr ⟨i,hit,w',hw',congrArg Subtype.val he'⟩
  intro y hy
  obtain ⟨i,_,w',hw',rfl⟩ := mem_iUnion₂.mp hy
  exact ⟨_,hw'.2,(hp i w' hw').symm⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
