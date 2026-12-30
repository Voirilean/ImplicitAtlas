import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Paired
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MatchBase

/-! Matching over an actual neighbourhood of all nodes, with one
holomorphic base map, and agreement with the specified isomorphism
on the central fibre. No compatibility over the smooth complement
is asserted here. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
variable {g n : ℕ}

theorem near_nodes (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (hne : (F.obj b).val.curve.nodes.Nonempty) (hks : KSInjective F b)
    (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) :
    ∃ (f : Q.B → F.B) (h : Q.T → F.T) (V : Set Q.B) (S : Set Q.T) (T : Set F.T),
      IsOpen V ∧ c ∈ V ∧ IsOpen S ∧ IsOpen T ∧ f c = b ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω h (S ∩ Q.F.proj ⁻¹' V) ∧
      (∀ x ∈ (F.obj b).val.curve.nodes, (Q.realise c (e.hom x)).val ∈ S) ∧
      (∀ x, (Q.realise c (e.hom x)).val ∈ S →
        h (Q.realise c (e.hom x)).val = (F.realise b x).val) ∧
      (∀ a ∈ V, BijOn h (S ∩ Q.F.proj ⁻¹' {a}) (T ∩ F.F.proj ⁻¹' {f a})) ∧
      (∀ y ∈ S ∩ Q.F.proj ⁻¹' V,
        y ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        h y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) := by
  classical
  obtain ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,_,_,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,_⟩ := paired hg F b hne Q c e
  obtain ⟨f,V,hV,hcV,hVU,hf,hfc,hfV,ht⟩ := match_base D hg hks Q c hU hc τ hτ h0
  let S := ⋃ j, O j
  let T := ⋃ j, D.Oplus j
  let u (i : Fin D.δ) (y : Q.T) := D.Z i (f (Q.F.proj y)) (X i y) (Y i y)
  let h (y : Q.T) := if hy : ∃ i, y ∈ O i then u hy.choose y else (F.realise b hne.choose).val
  have he : ∀ i, ∀ y ∈ O i, h y = u i y := by
    intro i y hy
    have hh : ∃ k, y ∈ O k := ⟨i,hy⟩
    have hi : hh.choose = i := by
      by_contra hne'
      exact hdisj _ _ hne' _ (hpr i y hy) y hh.choose_spec rfl y hy rfl rfl
    simp only [h,dif_pos hh,hi]
  have hmap : ∀ i, ∀ y ∈ O i, Q.F.proj y ∈ V → h y ∈ D.Oplus i ∧
      F.F.proj (h y) = f (Q.F.proj y) ∧ D.X i (h y) = X i y ∧ D.Y i (h y) = Y i y := by
    intro i y hy hy'
    rw [he i y hy]
    exact D.hinverse i _ (hfV hy') _ _ (hbound i y hy).1 (hbound i y hy).2
      ((hprod i y hy).trans (ht i _ hy').symm)
  refine ⟨f,h,V,S,T,hV,hcV,isOpen_iUnion hO,isOpen_iUnion D.hOplus,hfc,hf,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy.1
    let Ω := O i ∩ Q.F.proj ⁻¹' V
    have hΩ : IsOpen Ω := (hO i).inter (hV.preimage Q.F.proj_continuous)
    have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω Q.F.proj Ω :=
      Q.hol.contMDiffOn
    have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω
        (fun y => f (Q.F.proj y)) Ω := hf.comp h1 fun y hy => hy.2
    have h3 : ContMDiffOn 𝓘(ℂ, TotalModel g n)
        ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ)) ω
        (fun y => ((f (Q.F.proj y), X i y), Y i y)) Ω :=
      (h2.prod_mk ((hX i).mono inter_subset_left)).prod_mk ((hY i).mono inter_subset_left)
    have h4 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (u i) Ω :=
      (D.hZ i).comp h3 fun z hz => ⟨hfV hz.2,(hbound i z hz.1).1,(hbound i z hz.1).2,
        (hprod i z hz.1).trans (ht i _ hz.2).symm⟩
    have hm := hΩ.mem_nhds (show y ∈ Ω from ⟨hi,hy.2⟩)
    refine ((h4.contMDiffAt hm).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hm] with z hz
    exact he i z hz.1
  · intro x hx
    obtain ⟨j,rfl⟩ := D.hq_all x hx
    exact mem_iUnion.mpr ⟨j,hp j⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hx' := (hmatch i x).mpr hi
    obtain ⟨hx1,hx2⟩ := hcoord i x hx'
    have hc' : Q.F.proj (Q.realise c (e.hom x)).val = c := (Q.realise c _).property
    obtain ⟨h1,h2,h3,h4⟩ := hmap i _ hi (by rwa [hc'])
    exact D.hinj i _ h1 _ hx' (h2.trans (by rw [hc',hfc]; exact (F.realise b _).property.symm))
      (h3.trans hx1.symm) (h4.trans hx2.symm)
  · intro a ha
    have he' : ∀ i, ∀ y ∈ O i, Q.F.proj y = a → h y ∈ D.Oplus i ∧
        F.F.proj (h y) = f a ∧ D.X i (h y) = X i y ∧ D.Y i (h y) = Y i y := by
      intro i y hy hy'
      simpa only [hy'] using hmap i y hy (by rwa [hy'])
    refine ⟨?_,?_,?_⟩
    · intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy.1
      obtain ⟨h1,h2,_⟩ := he' j y hj hy.2
      exact ⟨mem_iUnion.mpr ⟨j,h1⟩,h2⟩
    · intro y hy z hz heq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy.1
      obtain ⟨j,hj⟩ := mem_iUnion.mp hz.1
      have h1 := he' i y hi hy.2
      have h2 := he' j z hj hz.2
      have hij : i = j := by
        by_contra hne'
        exact disjoint_left.mp (D.hdisj i j hne') h1.1 (heq ▸ h2.1)
      subst j
      rw [heq] at h1
      exact hinj i y hi z hj
        ((show Q.F.proj y = a from hy.2).trans (show Q.F.proj z = a from hz.2).symm)
        (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2)
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy.1
    have hy' : F.F.proj y = f a := hy.2
    obtain ⟨z,hz,hz',hx,hy''⟩ := hsurj i a (hVU ha) (D.X i y) (D.Y i y)
      (D.hbound i y hi).1 (D.hbound i y hi).2 (by rw [D.hprod i y hi,hy',ht i a ha])
    obtain ⟨h1,h2,h3,h4⟩ := he' i z hz hz'
    exact ⟨z,⟨mem_iUnion.mpr ⟨i,hz⟩,hz'⟩,D.hinj i _ h1 _ hi
      (h2.trans hy'.symm) (h3.trans hx) (h4.trans hy'')⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy.1
  obtain ⟨h1,_,h3,h4⟩ := hmap i y hi hy.2
  rw [← not_iff_not,hns i y hi,D.hns i _ h1,h3,h4]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
