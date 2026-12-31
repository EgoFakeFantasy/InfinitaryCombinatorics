import YesMetaZFC.SetTheory.Card.RegularSmallUnion
import Formalizations.CHBracket.RelativeInaccessible
import Formalizations.CHBracket.AlternatingRule

/-!
# Bounds strictly below the length

Each prefix can have a different bound. We use regularity when
collecting such bounds, and the strong limit property for traces.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}

variable (I : kpair_convention_l.Interpretation S) in
set_predicate SmallSet_d / smallSet_m (κ X) in S using I :=
  ⟪∃ a ∈ κ, Formula.satisfies_cardinalLessOrEqual_iff(X,a)⟫

namespace SmallSet_d
include Z

theoremₛ ordinal (lt : S.mem X κ) : SmallSet_d pairs κ X := by
  obtain ⟨f,b⟩ := ZF.exists_identityBijection zf pairs X
  exact ⟨X,lt,f,b.1⟩

theoremₛ mono (s : SmallSet_d pairs κ Y) (xy : S.CardinalLessOrEqual pairs X Y) :
    SmallSet_d pairs κ X := by
  obtain ⟨i,t,h⟩ := s
  exact ⟨i,t,le_comp zf xy h⟩

theoremₛ subset (s : SmallSet_d pairs κ Y) (xy : S.MemberSubset X Y) :
    SmallSet_d pairs κ X :=
  mono Z s (ZF.exists_inclusionInjection zf pairs xy)

theoremₛ power (lt : Inaccessible_d pairs κ) (s : SmallSet_d pairs κ X)
    (p : S.IsPowerSetOf Y X) : SmallSet_d pairs κ Y := by
  obtain ⟨i,t,h⟩ := s
  exact ZF.strong_power_bound_l pairs zf lt.2.2 t h p

theoremₛ product (lt : Inaccessible_d pairs κ) (x : SmallSet_d pairs κ X)
    (y : SmallSet_d pairs κ Y) (p : S.IsCartesianProduct pairs Q X Y) : SmallSet_d pairs κ Q := by
  obtain ⟨w,o,i⟩ := lt.1
  obtain ⟨a,ak,xa⟩ := x
  obtain ⟨b,bk,yb⟩ := y
  obtain ⟨ν,l,h,u,v⟩ := ZF.common_cardinal_l pairs zf lt.2.1.1.1 i ak bk
  exact ⟨ν,l,ZF.infinite_product_l pairs zf o h (le_comp zf xa u) (le_comp zf yb v) p⟩

theoremₛ union (lt : Inaccessible_d pairs κ) (s : SmallSet_d pairs κ X)
    (u : S.IsUnionOf Y X) (h : ∀ a, S.mem a X → SmallSet_d pairs κ a) : SmallSet_d pairs κ Y := by
  obtain ⟨w,o,i⟩ := lt.1
  obtain ⟨a,t,b⟩ := s
  exact ZFC.regular_small_union_l pairs Z o i lt.2.1 t b u h

theoremₛ image {f} (ord : S.IsOrdinal κ) (s : SmallSet_d pairs κ X)
    (fn : S.IsSetFunction pairs f) (dom : S.IsDomainOf pairs X f) (ran : S.IsRangeOf pairs Y f) :
    SmallSet_d pairs κ Y := by
  obtain ⟨a,t,b⟩ := s
  exact ⟨a,t,small_range Z (ord.mem t) b fn dom ran⟩

theoremₛ first {w} (lt : Inaccessible_d pairs κ) (wk : S.mem w κ)
    (one : S.IsHartogsNumber pairs X w) : S.mem X κ := by
  obtain ⟨P,p⟩ := ZF.exists_powerSet zf w
  obtain ⟨i,t,b⟩ := power Z lt (ordinal Z wk) p
  have c := ZF.cardinalLess_powerSet zf pairs p
  have no : ¬ S.mem i X := by
    intro l
    exact c.2 (ZF.equinumerous_of_cardinalLessOrEqual zf pairs c.1
      (le_comp zf b ((one.2 i (one.1.mem l)).mp l)))
  have o := lt.2.1.1.1
  exact (KP.ordinal_trichotomy_l kp (o.mem t) one.1).elim
    (fun e => e ▸ t) (fun h => o.transitive _ t _ (h.resolve_left no))

end SmallSet_d
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
