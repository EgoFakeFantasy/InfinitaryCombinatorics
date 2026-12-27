import Formalizations.CHBracket.ArraySplitting

/-!
# Least upper bounds of finite families of leaves

The bound of the leaves at depth l extending x is characterized
directly. This description is internal and determines the result
independently of the order of the binary joins.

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

set_predicate Bounds_d / arrayBounds_m (R T l n x p) in S :=
  ⟪∀ y q, arrayNode_sat_l(T,l,y,q) → historyTrunc_sat_l(n,y,x) → rd_entry0_sat_l(q,p,R)⟫

set_predicate Merge_d / arrayMerge_m (B R T l n x p) in S :=
  ⟪p ∈ B ∧ Bounds_d(R,T,l,n,x,p) ∧ ∀ q ∈ B, Bounds_d(R,T,l,n,x,q) → rd_entry0_sat_l(p,q,R)⟫

abbrev Bounds (π : Filtration S) (T l n x p) := Bounds_d (S := S) π.R T l n x p
abbrev Merge (π : Filtration S) (T l n x p) := Merge_d (S := S) π.B π.R T l n x p

theorem merge_unique (a : Merge π T l n x p) (b : Merge π T l n x q) : p = q :=
  π.anti a.1 b.1 (a.2.2 _ b.1 b.2.1) (b.2.2 _ a.1 a.2.1)

theorem live_above (b : S.mem q τ.Q) (hp : π.Has p) (e : π.Le q p) : S.mem p τ.Q := by
  obtain ⟨a,m,t⟩ := τ.root b
  obtain ⟨c,v⟩ := π.cut (.inr τ.cut) hp
  exact (τ.live _).mpr ⟨hp,_,τ.up _ _ m v.1 (π.mono (τ.has b) hp e t v),v⟩

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem leaf (a : Node_d (S := S) T l x p) : Merge π T l l x p :=
  ⟨v₀.condition a,fun _ _ b t => v₀.lower a b (.inl rfl) t,
    fun _ _ u => u _ _ a (trunc_id (v₀.point a).2.1)⟩

theorem leaf_value (hl : S.mem l w) (sx : S.MemberSubset x l)
    (m : Merge π T l l x p) : Node_d (S := S) T l x p := by
  obtain ⟨q,b⟩ := v₀.node hl sx
  exact merge_unique (v₀.leaf b) m ▸ b

theorem merge_live (hl : S.mem l w) (nl : n = l ∨ S.mem n l) (sx : S.MemberSubset x n)
    (m : Merge π T l n x p) : S.mem p τ.Q := by
  obtain ⟨q,b⟩ := v₀.node hl (x := x) (fun _ e => v₀.sub hl nl _ (sx _ e))
  exact live_above (v₀.point b).2.2 m.1 (m.2.1 _ _ b (trunc_id sx))

theorem ancestor (m : Merge π T l n x p) (b : Node_d (S := S) T n x q)
    (nl : n = l ∨ S.mem n l) : π.Le p q :=
  m.2.2 _ (v₀.condition b) fun _ _ c t => v₀.lower b c nl t

theorem descendant (a : Merge π T l n x p) (b : Merge π T l m y q)
    (nm : n = m ∨ S.mem n m) (hm : S.mem m w) (t : Trunc_d (S := S) n y x) : π.Le q p :=
  b.2.2 _ a.1 fun _ _ c z => a.2.1 _ _ c (trunc_comp (v₀.sub hm nm) z t)

theorem deeper (a : Merge π T l n x p) (b : Merge π T m n x q)
    (hl : S.mem l w) (nl : n = l ∨ S.mem n l) (lm : l = m ∨ S.mem l m) : π.Le q p := by
  refine b.2.2 _ a.1 ?_
  intro y r c t
  obtain ⟨z,u⟩ := truncate π.z l y
  obtain ⟨s,d⟩ := v₀.node hl (trunc_sub u)
  exact π.trans (v₀.condition c) (v₀.condition d) a.1 (v₀.lower d c lm u)
    (a.2.1 _ _ d (trunc_between (v₀.sub hl nl) u t))

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
