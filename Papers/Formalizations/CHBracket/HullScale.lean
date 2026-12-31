import YesMetaZFC.SetTheory.HereditaryClosure
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound
import Formalizations.CHBracket.RelativeRank
import Formalizations.CHBracket.RowCardinality

/-!
# Cardinal bounds for constructing the source of a measure

We work in any model of ZFC. A set of size at most κ may be enlarged
by κ many sets of size at most κ. Short sets have size strictly below κ.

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

structure Scale (κ : S.Domain) where
  zfc : S.Models ZFC
  ω : S.Domain
  hw : S.IsOmega ω
  lt : S.mem ω κ
  reg : S.IsRegularCardinal (pairing zfc) κ
  strong : S.IsStrongLimitCardinal (pairing zfc) κ

namespace Scale
variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include M

abbrev zf := ZFC.models_zf_l M.zfc
abbrev kp := ZF.modelsKP M.zf
abbrev card := M.reg.isCardinal
abbrev ord := M.card.1
abbrev lim := M.reg.isLimitOrdinal

theorem inf : S.IsInfiniteCardinal I M.ω κ :=
  ⟨M.card,ZF.exists_inclusionInjection M.zf I (M.ord.transitive _ M.lt)⟩

theorem sub (h : S.MemberSubset A B) (b : size B C) : size A C :=
  le_comp M.zf (ZF.exists_inclusionInjection M.zf I h) b

theorem refl (X : S.Domain) : size X X :=
  ZF.exists_inclusionInjection M.zf I (fun _ b => b)

theorem bigger (h : short A) : size A κ := by
  obtain ⟨a,m,b⟩ := h
  exact le_comp M.zf b (ZF.exists_inclusionInjection M.zf I (M.ord.transitive _ m))

theorem binary (a : size A κ) (b : size B κ) :
    ∃ C, size C κ ∧ S.IsUnionOfTwo C A B := by
  obtain ⟨C,u⟩ := union_two M.kp A B
  exact ⟨_,ZF.infinite_union_two_l I M.zf M.hw M.inf a b u,u⟩

theorem insert (a : size A κ) (x : S.Domain) :
    ∃ C, size C κ ∧ ∀ y, S.mem y C ↔ S.mem y A ∨ y = x := by
  obtain ⟨C,u⟩ := KP.exists_insert M.kp A x
  exact ⟨_,ZF.infinite_insert_l I M.zf M.hw M.inf a u,u⟩

theorem join (a : size A κ) (h : ∀ x, S.mem x A → size x κ) :
    ∃ C, size C κ ∧ S.IsUnionOf C A := by
  obtain ⟨C,u⟩ := KP.exists_union M.kp A
  exact ⟨_,ZFC.infinite_union_l I M.zfc M.hw M.inf a u h,u⟩

theorem square (a : size A κ) : ∃ P, S.IsCartesianProduct I P A A ∧ size P κ := by
  obtain ⟨P,p⟩ := KP.kprod_exists_l M.kp A A
  exact ⟨_,p,ZF.infinite_product_l I M.zf M.hw M.inf a a p⟩

end Scale

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
