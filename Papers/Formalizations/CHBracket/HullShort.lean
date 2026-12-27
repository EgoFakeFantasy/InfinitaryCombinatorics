import Formalizations.CHBracket.HullScale

/-!
# Bounding the family of short subsets

An injection into κ sends short subsets into Vκ. Given that injection,
the original subset is recovered from its image.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K G Q N X Y V W P C O
  a b c d e f g h i j k l m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

namespace Scale
variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include M

theorem rank (v : V_d I κ V) : size V κ := by
  obtain ⟨f,b⟩ := ZFC.inaccessible_enumeration_l I M.zfc M.hw M.lt M.reg M.strong v
  obtain ⟨g,k⟩ := Structure.Equinumerous.symm M.zf I ⟨f,b⟩
  exact ⟨g,k.1⟩

theorem code (v : V_d I κ V) (j : S.IsSetFunctionFromTo I f A κ)
    (s : S.MemberSubset B A) (b : short B) (im : Ev_image_d I f B Y) : S.mem Y V := by
  have sub : S.MemberSubset Y V := fun _ t => ZF.v_ordinal_mem_l I M.zf v (im.sub_l I j _ t)
  obtain ⟨g,u⟩ := ZF.exists_restriction M.zf I f B
  have t := u.isSetFunctionFromTo j s
  have ran : S.IsRangeOf I Y g := fun y =>
    (im y).trans (exists_congr fun x => (u.2 x y).symm)
  obtain ⟨μ,l,m⟩ := SmallSet_d.image M.zfc M.ord b t.1 t.2.1 ran
  exact ZFC.h_small_closed_l I M.zfc M.hw M.reg M.lt
    (ZFC.inaccessible_hereditary_l I M.zfc M.hw M.lt M.reg M.strong v) sub l m

theorem pull (j : S.IsSetInjectionFromTo I f A κ)
    (s : S.MemberSubset B A) (im : Ev_image_d I f B Y) (t : Ev_image_d I f C Y) :
    S.MemberSubset B C := by
  intro x b
  obtain ⟨y,_,e⟩ := j.1.2.2 _ (s _ b)
  obtain ⟨z,u,d⟩ := (t _).mp ((im _).mpr ⟨x,b,e⟩)
  exact j.2 z x y d e ▸ u

theorem short_family (a : size A κ) (h : ∀ B, S.mem B X → S.MemberSubset B A ∧ short B) :
    size X κ := by
  obtain ⟨f,j⟩ := a
  have z := M.zf
  obtain ⟨V,v⟩ := ZF.v_exists_l I z M.ord
  obtainₛ g, t, e := ⟪B ∈ X ↦ Y ∈ V | ev_image_sat_l(f,B,Y)⟫ using (pairing M.zfc)
  case bound => exact fun _ _ m => M.code v j.1 (h _ m).1 (h _ m).2
  case total => exact fun _ m => ev_image_l I z j.1 (h _ m).1
  case unique => exact fun _ _ _ _ => Ev_image_d.unique_l I z.1
  refine le_comp z ⟨g,t,fun B C Y p q => ?_⟩ (M.rank v)
  obtain ⟨b,u⟩ := (e B Y).mp p
  obtain ⟨c,d⟩ := (e C Y).mp q
  exact z.1.eq_of_same_members _ _ fun x =>
    ⟨M.pull j (h _ b).1 u d x,M.pull j (h _ c).1 d u x⟩

end Scale

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
