import InfinitaryCombinatorics.Compatibility
import InfinitaryCombinatorics.PCF
import InfinitaryCombinatorics.PCF.Sh805.RowLaws
import R0
import R0.Basic
import R0.LowerBound
import R0.SplittingNumber
import R0.Transport

/-! These historical imports build together with the native declaration owners. -/
open Set Cardinal InfinitaryCombinatorics

example {X : Type*} (A : Set (Set X)) :
    R0.AlmostDisjoint A ↔ A.Infinite ∧ ADFamily A := infinite_ad_iff A

example {X : Type*} (A : Set (Set X)) (hA : A.Countable) :
    FinIntersecting A := finIntersecting_of_countable A hA

example {X : Type} (A : Set (Set X)) (hA : #A < R0.splittingNumber) :
    R0.FinIntersecting A := R0.finIntersecting_of_card_lt A hA

#check R0.nonFinIntersectingNumber_eq_splittingNumber
#check InfinitaryCombinatorics.PCF.CutLaw
