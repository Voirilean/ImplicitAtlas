import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Evaluation
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OrdinaryDrop

/-! Pardon (B.1.9). Vary ordinary marks, allowing coincidences with erased labels. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open Label

set_option maxHeartbeats 1800000 in
theorem change_labels {g n ℓ r : ℕ} (hg : stableRange g (n+ℓ)) (hr : stableRange g (n+r))
    (P : CurvePatch g (n+ℓ)) (hP : WT.HolomorphicPatch P) :
    variation (n := n) (ℓ := ℓ) P r := by
  letI := labelTop P r
  intro y hy hs
  obtain ⟨V,U,β,φ,ha,h0,hβ,hf,hφ,h⟩ := source P hP y hy
  let G := extended P hP hg V U h hf
  obtain ⟨S,f,q,ho,hz,hfc,hqc,he⟩ := recover P hP hg V U h y rfl ha h0 hφ
  have hstable := cut_stable P hP hg V U h hβ (f y) y (he y hz).1 hy hs
  obtain ⟨R,hR,W,d,u,hW,hw,hd,hu,hi⟩ := drop_locally (count n ℓ r) hr G (f y) hstable
  let L := S ∩ f ⁻¹' W
  refine ⟨R,hR.1,L,d ∘ f,u ∘ q,hfc.isOpen_inter_preimage ho hW,⟨hz,hw⟩,
    hd.comp (hfc.mono inter_subset_left) (fun _ h' => h'.2),?_,?_⟩
  · refine hu.comp (hqc.mono (show domain L ⊆ domain S from fun _ h' => ⟨h'.1.1,h'.2⟩)) ?_
    rintro ⟨z,x⟩ ⟨⟨hzS,hzW⟩,hx⟩
    have hp : G.F.proj (q (z,x)) = f z := ((he z hzS).2 x hx).1
    exact (show G.F.proj (q (z,x)) ∈ W from hp.symm ▸ (show f z ∈ W from hzW))
  intro z hz'
  obtain ⟨i,hii⟩ := hi (f z) hz'.2
  exact eval_descend P hP hg V U h hβ hf (f z) z (he z hz'.1).1 (fun x => q (z,x))
    (he z hz'.1).2 R (d (f z)) u i hii

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
