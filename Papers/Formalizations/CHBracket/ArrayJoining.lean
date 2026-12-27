import Formalizations.CHBracket.ArrayProjection

/-!
# Joining the bounds of sibling subtrees

The two bounds have the same prefix at the splitting coordinate.
At grade zero the canonical fork law therefore joins them, even
when their common upper fork comes from an earlier thinning.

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

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

theorem child_case (Z : S.Models ZFC) (sc : S.SuccessorOf m n)
    (t : Trunc_d (S := S) n y x) (sy : S.MemberSubset y m) (ny : S.mem n y)
    (a : Trunc_d (S := S) n z x) :
    Trunc_d (S := S) m z x ∨ Trunc_d (S := S) m z y := by
  obtain ⟨u,h⟩ := truncate Z m z
  have e := trunc_between (succ_sub sc) h a
  by_cases c : S.mem n u
  · have eq := last_bit Z sc (trunc_sub h) sy e t (iff_of_true c ny)
    exact .inr (eq ▸ h)
  have sx := trunc_sub t
  have eq := last_bit Z sc (trunc_sub h) (fun _ b => succ_sub sc _ (sx _ b))
    e (trunc_id sx) (iff_of_false c (no_bit Z sx))
  exact .inl (eq ▸ h)

theorem join_merge (Z : S.Models ZFC) (sc : S.SuccessorOf m n)
    (t : Trunc_d (S := S) n y x) (sy : S.MemberSubset y m) (ny : S.mem n y)
    (a : Merge π T l m x q) (b : Merge π T l m y r)
    (hp : π.Has p) (j : π.Join q r p) (nodes : ∀ z s, Node_d (S := S) T l z s → π.Has s) :
    Merge π T l n x p := by
  refine ⟨hp,?_,?_⟩
  · intro z s v u
    rcases child_case Z sc t sy ny u with g|g
    · exact π.trans (nodes _ _ v) a.1 hp (a.2.1 _ _ v g) j.1.1
    exact π.trans (nodes _ _ v) b.1 hp (b.2.1 _ _ v g) j.1.2.1
  intro s hs g
  exact j.2 _ hs (a.2.2 _ hs fun _ _ v u =>
    g _ _ v (trunc_comp (succ_sub sc) u (trunc_id (trunc_sub t))))
    (b.2.2 _ hs fun _ _ v u => g _ _ v (trunc_comp (succ_sub sc) u t))

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem join (comb : π.Combines) (hl : S.mem l w) (hm : S.mem m w)
    (ml : m = l ∨ S.mem m l) (sc : S.SuccessorOf m n) (e : Rd_entry_d n i K)
    (t : Trunc_d (S := S) n y x) (sy : S.MemberSubset y m) (ny : S.mem n y)
    (a : Merge π T l m x q) (b : Merge π T l m y r) :
    ∃ p, Merge π T l n x p ∧ g₀.Fork i p q r ∧ π.Join q r p := by
  have sx : S.MemberSubset x m := fun _ h => succ_sub sc _ (trunc_sub t _ h)
  obtain ⟨q',bq⟩ := v₀.node hm sx
  obtain ⟨r',br⟩ := v₀.node hm sy
  obtain ⟨s,u,v,f,c,d⟩ := v₀.ordered sc e bq br t ny
  have ei := v₀.active e
  obtain ⟨hu,hv,_⟩ := g₀.fork_spec ei f
  have qu := π.trans a.1 (v₀.condition bq) hu (v₀.ancestor a bq ml) c
  have rv := π.trans b.1 (v₀.condition br) hv (v₀.ancestor b br ml) d
  obtain ⟨o,emp,ho⟩ := v₀.omega.1.1
  obtain ⟨j,next,hj⟩ := v₀.omega.1.2 _ ho
  obtain ⟨z,qz⟩ := π.cut (.inr (g₀.below ei)) a.1
  have rz := v₀.merge_projection hl ml sx sy a b (g₀.below ei) (v₀.same_before e t sy sc) qz
  obtain ⟨p,h,_,_,_,g⟩ := g₀.fork_up v₀.omega comb ei ho hj next f a.1 b.1 qu rv qz rz
    (g₀.keep_zero ei ho emp hu a.1 qu) (g₀.keep_zero ei ho emp hv b.1 rv)
  exact ⟨p,join_merge π.z sc t sy ny a b h.1 g (fun _ _ m' => v₀.condition m'),h,g⟩

theorem fork_of_merge (comb : π.Combines) (hl : S.mem l w) (hm : S.mem m w)
    (ml : m = l ∨ S.mem m l) (sc : S.SuccessorOf m n) (e : Rd_entry_d n i K)
    (t : Trunc_d (S := S) n y x) (sy : S.MemberSubset y m) (ny : S.mem n y)
    (c : Merge π T l n x p) (a : Merge π T l m x q) (b : Merge π T l m y r) :
    g₀.Fork i p q r ∧ π.Join q r p := by
  obtain ⟨s,h,g⟩ := v₀.join comb hl hm ml sc e t sy ny a b
  exact merge_unique h c ▸ g

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
