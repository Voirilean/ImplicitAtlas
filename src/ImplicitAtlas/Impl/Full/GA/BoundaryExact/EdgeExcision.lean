import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit

/-! Pardon A.6.2 and Definition 4.1.3: compatibility of point transport
with changes of the source and target coordinates. -/

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : Type} [CommRing R]

private theorem pointMap_cast_target (x : X) (y z : Y) (e : y = z) (n : ℕ)
    (f g : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {z}ᶜ)
    (he : ∀ v, f v = g v) (v : HA.pointH R x n) :
    cast (congrArg (fun t : Y => ↥(HA.pointH R t n)) e) (HA.pointMap R x y n f hf v) =
      HA.pointMap R x z n g hg v := by
  subst z
  exact DFunLike.congr_fun (pointMap_congr' x y n (ContinuousMap.ext he) hf hg) v

private theorem pointHomeomorph_apply (e : X ≃ₜ Y) (x : X) (n : ℕ)
    (v : HA.pointH R x n) :
    HA.pointHomeomorph R e x n v =
      HA.pointMap R x (e x) n ⟨e, e.continuous⟩
        (fun _ h he => h (e.injective he)) v := rfl

/-- After taking a representative in the open source, the inverse excision
step cancels. -/
private theorem transport_inclusion [T2Space X] [T2Space Y] (u : HA.PointExcision R)
    (f : PartialHomeomorph X Y) (w : X) (hw : w ∈ f.source) (n : ℕ)
    (v : HA.pointH R (⟨w,hw⟩ : f.source) n) :
    HA.pointTransport R u f w hw n (HA.pointInclusion R f.source w hw n v) =
      HA.pointInclusion R f.target (f w) (f.map_source hw) n
        (HA.pointHomeomorph R f.toHomeomorphSourceTarget ⟨w,hw⟩ n v) := by
  let i := LinearEquiv.ofBijective _ (u X f.source f.open_source w hw n)
  change HA.pointInclusion R f.target (f w) (f.map_source hw) n
      (HA.pointHomeomorph R f.toHomeomorphSourceTarget ⟨w,hw⟩ n (i.symm (i v))) = _
  rw [i.symm_apply_apply]

/-- Excision transport is natural under conjugation on the actual chart domain. -/
theorem transportSquare (R : Type) [CommRing R] (u : HA.PointExcision R)
    {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace U'] [TopologicalSpace V'] [T2Space U] [T2Space V]
    [T2Space U'] [T2Space V'] (a : U ≃ₜ U') (b : V ≃ₜ V')
    (f : PartialHomeomorph U V) (g : PartialHomeomorph U' V')
    (hs : ∀ w, w ∈ f.source ↔ a w ∈ g.source)
    (ht : ∀ w ∈ f.source, g (a w) = b (f w))
    (w : U) (hw : w ∈ f.source) (n : ℕ) (x : HA.pointH R w n) :
    cast (congrArg (fun v : V' => ↥(HA.pointH R v n)) (ht w hw))
      (HA.pointTransport R u g (a w) ((hs w).mp hw) n (HA.pointHomeomorph R a w n x)) =
    HA.pointHomeomorph R b (f w) n (HA.pointTransport R u f w hw n x) := by
  obtain ⟨v,rfl⟩ := (u U f.source f.open_source w hw n).surjective x
  let r : C(↥f.source, ↥g.source) :=
    ⟨fun z => ⟨a z.val, (hs z.val).mp z.property⟩,
     (a.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : Set.MapsTo r {(⟨w,hw⟩ : f.source)}ᶜ {(⟨a w,(hs w).mp hw⟩ : g.source)}ᶜ := by
    intro z hz he
    exact hz (Subtype.ext (a.injective (congrArg Subtype.val
      (show r z = ⟨a w,(hs w).mp hw⟩ from he))))
  have src : HA.pointHomeomorph R a w n (HA.pointInclusion R f.source w hw n v) =
      HA.pointInclusion R g.source (a w) ((hs w).mp hw) n
        (HA.pointMap R _ _ n r hr v) := by
    rw [pointHomeomorph_apply]
    unfold HA.pointInclusion
    rw [pointMap_comp_apply', pointMap_comp_apply']
    rfl
  rw [src, transport_inclusion u g (a w) ((hs w).mp hw) n (HA.pointMap R _ _ n r hr v),
    transport_inclusion u f w hw n v]
  simp only [pointHomeomorph_apply, HA.pointInclusion, pointMap_comp_apply']
  -- The image point under the source-target homeomorphism is definitionally
  -- the subtype element used by the target inclusion.
  erw [pointMap_comp_apply', pointMap_comp_apply']
  exact pointMap_cast_target (R := R) (⟨w,hw⟩ : f.source) (g (a w)) (b (f w))
    (ht w hw) n _ _ _ _ (fun z => ht z.val z.property) v

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end
