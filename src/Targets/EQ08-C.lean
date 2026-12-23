import Mathlib
import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

open ImplicitAtlas.Full.EQ

/-- `CircleLocalization` is the transparent conjunction of the five §8 statements. -/
example : CircleLocalization → CircleGysinStatement := fun h => h.1
example : CircleLocalization → CircleVanishingStatement := fun h => h.2.1
example : CircleLocalization → CircleQuotientComparisonStatement := fun h => h.2.2.1
example : CircleLocalization → CircleMFStatement := fun h => h.2.2.2.1
example : CircleLocalization → CircleLocalizationStatement := fun h => h.2.2.2.2

/-- Every quantified piece of Theorem 8.7.13 is a proposition. -/
example {X : ImplicitAtlas.Full.FA.SimpBase.{0}} : Prop := CircleLocalizationStatement
