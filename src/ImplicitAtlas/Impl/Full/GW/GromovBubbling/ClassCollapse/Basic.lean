import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse.Core
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Basic

/-! Nearby fibres of a holomorphic nodal family collapse onto the central fibre preserving the
fundamental class, assembled from the surface, gluing and collapse-map theorems. -/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open Set
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse

theorem Basic.proved : ∀ {g m : ℕ} (P : DM.CurvePatch g m), CurvePatchHolomorphic P →
    ∀ (b₀ : P.B) (U : Set (P.T × P.T)), IsOpen U → Set.diagonal P.T ⊆ U →
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧
      ∀ b ∈ V, ∃ φ : C((P.obj b).val.curve.C, (P.obj b₀).val.curve.C),
        (∀ z : (P.obj b).val.curve.C,
          ((P.realise b z).val, (P.realise b₀ (φ z)).val) ∈ U) ∧
        ∀ (c : AN.SingHom.Homology 2 (P.obj b).val.curve.surface.carrier),
          AN.IsFundamentalClass (P.obj b).val.curve.surface c →
          ∃ c₀ : AN.SingHom.Homology 2 (P.obj b₀).val.curve.surface.carrier,
            AN.IsFundamentalClass (P.obj b₀).val.curve.surface c₀ ∧
            AN.SingHom.homologyMap
              (φ.comp ⟨(P.obj b).val.curve.ν, (P.obj b).val.curve.isQuotientMap.continuous⟩) 2 c =
              AN.SingHom.homologyMap
                ⟨(P.obj b₀).val.curve.ν, (P.obj b₀).val.curve.isQuotientMap.continuous⟩ 2 c₀ :=
  core ClassCollapseSurface.Basic.proved ClassCollapseGluing.Basic.proved
    ClassCollapseRetract.Basic.proved

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapse

end
