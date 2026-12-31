import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoStages ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages

/-- Local continuous tracking of a nonempty thickened map neighborhood into a curve patch `Q₀`
corresponding to some chosen thickening datum `i₀ ∈ B`, together with continuous stabilizing marks,
hypersurface intersection points, and fibre coordinate map `u₀`. -/
def NonemptyTrack : Prop :=
  PerturbedC1Close →
    Wrap (fun {_ _ _ _ _ _ _ _ J g n _ _} data β _ τ _ B a S =>
      letI := τ B
      let α := FinFam data B
      Nonempty ↥B →
      ∃ (i₀ : ↥B) (Q₀ : CurvePatch g (n + (α i₀).r)),
        (∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + (α i₀).r)) ω
          (fun z => ((Q₀.geom.norm b).ν z).val)) ∧
        ∃ (V₀ : Set (ThickenedMapSpace J β α)), IsOpen V₀ ∧ a.classOf ∈ V₀ ∧
        ∃ (c : ThickenedMapSpace J β α → Q₀.B)
          (w : ThickenedMapSpace J β α → Fin S.stab.ℓ → Q₀.T)
          (x : ThickenedMapSpace J β α → ∀ i : ↥B, Fin (α i).r → Q₀.T)
          (u₀ : (α i₀).C → Q₀.T) (U₀ : Set (α i₀).C),
          ContinuousOn c V₀ ∧
          (∀ k, ContinuousOn (fun y => w y k) V₀) ∧
          (∀ i j, ContinuousOn (fun y => x y i j) V₀) ∧
          IsOpen U₀ ∧ ContinuousOn u₀ U₀ ∧
          (∀ y ∈ V₀, ∀ r : StableThickened J β α, r.classOf = y →
            (∀ z, r.val.φ i₀ z ∈ U₀) ∧
            ∃ κ : MarkedCurve.Iso r.val.domain
              (dropAux (n := n) (r := (α i₀).r) (Q₀.obj (c y)).val),
              (∀ z, u₀ (r.val.φ i₀ z) = (Q₀.realise (c y) (κ.hom z)).val) ∧
              (∀ k, ∃ z : r.val.domain.curve.C,
                w y k = (Q₀.realise (c y) (κ.hom z)).val ∧ r.val.u z ∈ S.stab.D.interior) ∧
              (∀ i, ∃ e_i : ↥(r.val.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r,
                ∀ j, x y i j = (Q₀.realise (c y) (κ.hom (e_i.symm j).val)).val)) ∧
          (∃ κ₀ : MarkedCurve.Iso a.val.domain
            (dropAux (n := n) (r := (α i₀).r) (Q₀.obj (c a.classOf)).val),
            (∀ z, u₀ (a.val.φ i₀ z) = (Q₀.realise (c a.classOf) (κ₀.hom z)).val) ∧
            (∀ k, w a.classOf k = (Q₀.realise (c a.classOf) (κ₀.hom (S.stab.y k))).val) ∧
            (∀ i j, x a.classOf i j =
              (Q₀.realise (c a.classOf) (κ₀.hom ((S.enumerate i).symm j).val)).val)))

/-- Local continuous section of remarking isomorphisms between two stable curve patches `P` and `Q`. -/
def LocalRemarkSection : Prop :=
  ∀ {g n ℓ r : ℕ},
    stableRange g (n + ℓ) → stableRange g (n + r) →
    ∀ (P : CurvePatch g (n + ℓ)) (Q : CurvePatch g (n + r)),
      (∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + ℓ)) ω
        (fun z => ((P.geom.norm b).ν z).val)) →
      (∀ b, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + r)) ω
        (fun z => ((Q.geom.norm b).ν z).val)) →
      ∀ (b₀ : P.B) (c₀ : Q.B) (y₀ : Fin r → (P.obj b₀).val.curve.C)
        (h₀ : legalMarks (P.obj b₀).val.curve.ν
          (newLabels (n := n) (ℓ := ℓ) (P.obj b₀).val y₀))
        (iso₀ : MarkedCurve.Iso
          (remarkCurve (n := n) (ℓ := ℓ) (P.obj b₀).val y₀ h₀) (Q.obj c₀).val),
      ∃ (U : Set (P.B × (Fin r → P.T))),
        IsOpen U ∧ (b₀, fun k => (P.realise b₀ (y₀ k)).val) ∈ U ∧
        ∃ (c : P.B × (Fin r → P.T) → Q.B)
          (f : (P.B × (Fin r → P.T)) × P.T → Q.T),
          ContinuousOn c U ∧
          ContinuousOn f {z : (P.B × (Fin r → P.T)) × P.T | z.1 ∈ U ∧ P.F.proj z.2 = z.1.1} ∧
          c (b₀, fun k => (P.realise b₀ (y₀ k)).val) = c₀ ∧
          (∀ z, f ((b₀, fun k => (P.realise b₀ (y₀ k)).val), (P.realise b₀ z).val) =
            (Q.realise c₀ (iso₀.hom z)).val) ∧
          ∀ (b : P.B) (y : Fin r → (P.obj b).val.curve.C),
            (b, fun k => (P.realise b (y k)).val) ∈ U →
            ∃ (h : legalMarks (P.obj b).val.curve.ν
                (newLabels (n := n) (ℓ := ℓ) (P.obj b).val y))
              (e : MarkedCurve.Iso
                (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val y h)
                (Q.obj (c (b, fun k => (P.realise b (y k)).val))).val),
              ∀ z, f ((b, fun k => (P.realise b (y k)).val), (P.realise b z).val) =
                (Q.realise (c (b, fun k => (P.realise b (y k)).val)) (e.hom z)).val

end ImplicitAtlas.Full.GW.SliceHomeoBwdNonemptyStages
end
