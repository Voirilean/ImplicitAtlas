import ImplicitAtlas.Specs.Full.SA.RigidPullbackData

/-! Compactly supported pullback for a proper map, Pardon A.9.2 and A.9.4(ii). -/
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : Type} [CommRing R]
  (f : C(X,Y)) (hf : IsProperMap f) (F : OpenPresheaf R X)
  {K L : KSet Y}

/-- Properness supplies compact inverse images, ordered by inclusion. -/
theorem supportInverse_mono (h : K ≤ L) :
    supportInverse f hf K ≤ supportInverse f hf L :=
  Set.preimage_mono h

variable [T2Space X] [T2Space Y]

/-- On a rigid cover the enlargement square is the naturality square for
restriction to a face of the inverse image cover, with the usual Čech signs. -/
theorem supportPull_cover_mono (h : K ≤ L) (V : RigidCover Y) :
    (sheafSystemMap (Support.enlarge (pushforward f F) h) V).total ≫
        (sheafPullDatum f (Support.presheaf F (supportInverse f hf L)) V).pullback =
    (sheafPullDatum f (Support.presheaf F (supportInverse f hf K)) V).pullback ≫
        (sheafSystemMap (Support.enlarge F (supportInverse_mono f hf h)) (rigidPull f V)).total := by
  apply PullDatum.pullback_natural
  intro S
  exact (openZeroMap (Support.enlarge F (supportInverse_mono f hf h))).naturality
    (homOfLE (rigidOpenFace_inverse f V S).le).op

/-- The fixed-support pullbacks commute with enlargement after passing to
the direct limit over covers. -/
theorem supportPull_mono (h : K ≤ L) :
    supportMono (pushforward f F) h ≫ supportPull f hf F L =
    supportPull f hf F K ≫ supportMono F (supportInverse_mono f hf h) := by
  refine colimit.hom_ext fun V => ?_
  change supportCechIn (pushforward f F) K V ≫
      (supportMono (pushforward f F) h ≫ supportPull f hf F L) =
    supportCechIn (pushforward f F) K V ≫
      (supportPull f hf F K ≫ supportMono F (supportInverse_mono f hf h))
  rw [← Category.assoc, supportCechIn_supportMono, Category.assoc, supportPull_ι,
    ← Category.assoc, supportPull_cover_mono, Category.assoc,
    ← Category.assoc (supportCechIn (pushforward f F) K V), supportPull_ι,
    Category.assoc, supportCechIn_supportMono]

/-- Pardon A.9.4(ii), obtained by descent along the compact supports in Y. -/
def compactSupportPull :
    compactSupportCech (pushforward f F) ⟶ compactSupportCech F :=
  colimit.desc (compactSupportFunctor (pushforward f F))
    { pt := compactSupportCech F
      ι := { app := fun K => supportPull f hf F K ≫ compactSupportCechIn F (supportInverse f hf K)
             naturality := by
               intro K L i
               change supportMono (pushforward f F) (leOfHom i) ≫
                   supportPull f hf F L ≫ compactSupportCechIn F (supportInverse f hf L) =
                 (supportPull f hf F K ≫ compactSupportCechIn F (supportInverse f hf K)) ≫ 𝟙 _
               rw [Category.comp_id, ← Category.assoc, supportPull_mono,
                 Category.assoc, supportMono_compactIn] } }

theorem compactSupportPull_ι (K : KSet Y) :
    compactSupportCechIn (pushforward f F) K ≫ compactSupportPull f hf F =
      supportPull f hf F K ≫ compactSupportCechIn F (supportInverse f hf K) :=
  colimit.ι_desc _ _

/-- Computing the compactly supported pullback on a single cover and support. -/
theorem compactSupportPull_cover (K : KSet Y) (V : RigidCover Y) :
    supportCechIn (pushforward f F) K V ≫ compactSupportCechIn (pushforward f F) K ≫
      compactSupportPull f hf F =
    (sheafPullDatum f (Support.presheaf F (supportInverse f hf K)) V).pullback ≫
      supportCechIn F (supportInverse f hf K) (rigidPull f V) ≫
      compactSupportCechIn F (supportInverse f hf K) := by
  rw [compactSupportPull_ι, ← Category.assoc, supportPull_ι, Category.assoc]

/-- Fixed-support compatibility characterizes the map on compact supports. -/
theorem compactSupportPull_unique
    (g : compactSupportCech (pushforward f F) ⟶ compactSupportCech F)
    (h : ∀ K : KSet Y, compactSupportCechIn (pushforward f F) K ≫ g =
      supportPull f hf F K ≫ compactSupportCechIn F (supportInverse f hf K)) :
    g = compactSupportPull f hf F :=
  colimit.hom_ext fun K => (h K).trans (compactSupportPull_ι f hf F K).symm

end ImplicitAtlas.Full.SA
end
