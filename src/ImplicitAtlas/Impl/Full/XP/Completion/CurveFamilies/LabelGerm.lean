import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LabelAction
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Projection

/-! Continuous ordered sections which agree at a point agree on a neighbourhood.
For each nonidentity group element one point of the central fibre witnesses
failure of the comparison, and the open projection propagates the witness. -/
noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

private theorem separated {X Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {l : Filter X} {f g : X → Z} {u v : Z} (hf : Tendsto f l (𝓝 u))
    (hg : Tendsto g l (𝓝 v)) (h : u ≠ v) : ∀ᶠ x in l, f x ≠ g x := by
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation h
  filter_upwards [hf (hU.mem_nhds hu), hg (hV.mem_nhds hv)] with x hx hy he
  exact Set.disjoint_left.mp hd hx (show f x ∈ V from he.symm ▸ (show g x ∈ V from hy))

variable {g n ℓ r : ℕ} {P : CurvePatch g (n+ℓ)} {Q : CurvePatch g (n+r)}
local notation "L" => LabelLift (n := n) (ℓ := ℓ) (r := r) P Q
local notation "Y" => PatchLabels P r

def labelTop (P : CurvePatch g (n+ℓ)) (r : ℕ) : TopologicalSpace (PatchLabels P r) :=
  TopologicalSpace.induced (fun y => (y.1, fun i => (P.realise y.1 (y.2 i)).val)) inferInstance

local instance : TopologicalSpace Y := labelTop P r

def domain (U : Set Y) : Set (Y × P.T) := {z | z.1 ∈ U ∧ P.F.proj z.2 = z.1.1}

def sectionOn (U : Set Y) (s : Y → L) (σ : Equiv.Perm (Fin r)) : Prop :=
  IsOpen U ∧ (∀ y ∈ U, param (s y) = y) ∧ (∀ y ∈ U, (s y).order = σ) ∧
  ContinuousOn (fun y => (s y).c) U ∧
  ContinuousOn (fun z : Y × P.T => ev (s z.1) z.2) (domain U)

theorem germ {U V : Set Y} {s t : Y → L} {σ τ : Equiv.Perm (Fin r)}
    (hs : sectionOn U s σ) (ht : sectionOn V t τ)
    {x : Y} (hu : x ∈ U) (hv : x ∈ V) (hx : s x = t x) :
    ∀ᶠ y in 𝓝 x, s y = t y := by
  haveI := Q.geom.base_hausdorff
  haveI := Q.geom.total_hausdorff
  have ho := (hs.2.2.1 x hu).symm.trans ((congrArg LabelLift.order hx).trans (ht.2.2.1 x hv))
  have hbase : Continuous (fun y : Y => y.1) :=
    (continuous_induced_dom : Continuous (fun y : Y =>
      (y.1, fun i => (P.realise y.1 (y.2 i)).val))).fst
  have hγ : ∀ γ : Q.G, ∀ᶠ y in 𝓝 x, related (s y) (t y) γ → γ = 1 := by
    intro γ
    by_cases h : γ = 1
    · exact Eventually.of_forall fun _ _ => h
    have hne : ¬ related (s x) (t x) γ := by
      rw [← hx]
      exact fun he => h (faithful _ _ he)
    unfold related at hne
    by_cases hb : γ • (s x).c = (t x).c
    · have hn : ¬ ∀ p, P.F.proj p = (s x).b → γ • ev (s x) p = ev (t x) p :=
        fun h => hne ⟨hb,h⟩
      push_neg at hn
      obtain ⟨p, hp, hneq⟩ := hn
      have hpx : P.F.proj p = x.1 := hp.trans (congrArg Sigma.fst (hs.2.1 x hu))
      have hu' : (x,p) ∈ domain U := ⟨hu,hpx⟩
      have hv' : (x,p) ∈ domain V := ⟨hv,hpx⟩
      have he : ∀ᶠ z in 𝓝[domain (U ∩ V)] (x,p),
          γ • ev (s z.1) z.2 ≠ ev (t z.1) z.2 := by
        apply separated _ _ hneq
        · exact (Q.actT γ).continuous.continuousAt.tendsto.comp
            ((hs.2.2.2.2 _ hu').mono (show domain (U ∩ V) ⊆ domain U from
              fun _ hz => ⟨hz.1.1,hz.2⟩))
        · exact (ht.2.2.2.2 _ hv').mono (show domain (U ∩ V) ⊆ domain V from
              fun _ hz => ⟨hz.1.2,hz.2⟩)
      obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp (eventually_nhdsWithin_iff.mp he)
      have hi := (patch_open P).image_mem_nhds hT
      rw [hpx] at hi
      filter_upwards [hS, hbase.continuousAt hi, hs.1.mem_nhds hu, ht.1.mem_nhds hv]
        with y hy hy' hyU hyV hrel
      obtain ⟨q,hq,hqy⟩ := hy'
      have h1 := hST (show (y,q) ∈ S ×ˢ T from ⟨hy,hq⟩)
      exact (h1 ⟨⟨hyU,hyV⟩,hqy⟩ (hrel.2 q
        (hqy.trans (congrArg Sigma.fst (hs.2.1 y hyU)).symm))).elim
    · have hs' := (hs.2.2.2.1.continuousAt (hs.1.mem_nhds hu)).tendsto
      have ht' := (ht.2.2.2.1.continuousAt (ht.1.mem_nhds hv)).tendsto
      have hsep := separated ((Q.actB γ).continuous.continuousAt.tendsto.comp hs') ht' hb
      exact hsep.mono (fun _ hne' hrel => (hne' hrel.1).elim)
  filter_upwards [eventually_all.mpr hγ, hs.1.mem_nhds hu, ht.1.mem_nhds hv]
    with y hy hyU hyV
  have hp := (hs.2.1 y hyU).trans (ht.2.1 y hyV).symm
  have hσ := (hs.2.2.1 y hyU).trans (ho.trans (ht.2.2.1 y hyV).symm)
  obtain ⟨γ,hγ'⟩ := compare _ _ hp hσ
  exact eq_of_one _ _ hp hσ (hy γ hγ' ▸ hγ')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
