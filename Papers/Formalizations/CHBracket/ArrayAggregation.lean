import Formalizations.CHBracket.ArrayJoining

/-!
# Existence and uniqueness of the finite subtree bounds

The aggregate at each depth is the least upper bound of the leaves
at that depth. These aggregates form an internal descending sequence.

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

set_predicate Exists_d / arrayExists_m (B R T l n) in S :=
  ⟪∀ x, x ⊆ n → ∃ p, arrayMerge_sat_l(B,R,T,l,n,x,p)⟫

set_predicate Aggregate_d / arrayAggregate_m (B R T l p) in S :=
  ⟪∃ o, Formula.satisfies_isEmpty_iff(o) ∧ arrayMerge_sat_l(B,R,T,l,o,o,p)⟫

abbrev Aggregate (π : Filtration S) (T l p) := Aggregate_d (S := S) π.B π.R T l p

theorem empty_eq (Z : S.Models ZFC) (e : ∀ x, ¬ S.mem x a) (f : ∀ x, ¬ S.mem x b) : a = b :=
  Z.1.eq_of_same_members _ _ fun _ => iff_of_false (e _) (f _)

theorem aggregate_at (e : ∀ x, ¬ S.mem x a) (v : Aggregate π T l p) :
    Merge π T l a a p := by
  obtain ⟨_,f,m⟩ := v
  exact empty_eq π.z f e ▸ m

theorem aggregate_unique (v : Aggregate π T l p) (u : Aggregate π T l q) : p = q := by
  obtain ⟨a,e,m⟩ := v
  exact merge_unique m (aggregate_at e u)

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem merge (comb : π.Combines) (hl : S.mem l w) (nl : n = l ∨ S.mem n l)
    (sx : S.MemberSubset x n) : ∃ p, Merge π T l n x p := by
  have zf' := ZFC.models_zf_l π.z
  let B := π.B
  let R := π.R
  obtainₛ X,g := ⟪r ∈ l | ¬ arrayExists_sat_l(B,R,T,l,r)⟫
  suffices v : Exists_d (S := S) B R T l n from v _ sx
  refine backward π.z v₀.omega hl (Exists_d (S := S) B R T l) ⟨_,g⟩ ?_ ?_ nl
  · intro y sy
    obtain ⟨q,c⟩ := v₀.node hl sy
    exact ⟨_,v₀.leaf c⟩
  intro j m jl hm sc h y sy
  obtain ⟨i,_,e⟩ := v₀.schedule.1.2.1 j (v₀.ordinal.transitive _ hl _ jl)
  obtain ⟨z,sz,t,b⟩ := add_bit π.z sc sy
  obtain ⟨q,u⟩ := h y fun _ c => succ_sub sc _ (sy _ c)
  obtain ⟨r,v⟩ := h z sz
  obtain ⟨p,d,_⟩ := v₀.join comb hl hm (v₀.after hl jl hm sc) sc e t sz b u v
  exact ⟨p,d⟩

theorem bottom (hl : S.mem l w) (o : ∀ z, ¬ S.mem z a) : a = l ∨ S.mem a l := by
  obtain ⟨b,f,hb⟩ := v₀.omega.1.1
  obtain rfl := empty_eq π.z o f
  rcases v₀.ordinal.compare_eq_l π.z.1 hb hl with e|e|e
  · exact .inl e
  · exact .inr e
  exact (o _ e).elim

theorem aggregate (comb : π.Combines) (hl : S.mem l w) : ∃ p, Aggregate π T l p := by
  obtain ⟨o,emp,_⟩ := v₀.omega.1.1
  obtain ⟨p,v⟩ := v₀.merge comb hl (v₀.bottom hl emp) (x := o) (fun _ h => h)
  exact ⟨p,o,emp,v⟩

theorem live_aggregate (hl : S.mem l w) (a : Aggregate π T l p) : S.mem p τ.Q := by
  obtain ⟨o,e,h⟩ := a
  exact v₀.merge_live hl (v₀.bottom hl e) (fun _ m => m) h

theorem decreasing (hl : S.mem l w) (lm : l = m ∨ S.mem l m)
    (a : Aggregate π T l p) (b : Aggregate π T m q) : π.Le q p := by
  obtain ⟨o,e,h⟩ := a
  exact v₀.deeper h (aggregate_at e b) hl (v₀.bottom hl e) lm

theorem aggregates (comb : π.Combines) :
    ∃ F, Fn0_d w τ.Q F ∧ ∀ l p, Rd_entry_d l p F → Aggregate π T l p := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let B := π.B
  let R := π.R
  obtain ⟨X,t⟩ := KP.kprod_exists_l kp' w τ.Q
  obtainₛ F,c := ⟪z ∈ X | ∃ l p, kpair0_sat_l(z,l,p) ∧ arrayAggregate_sat_l(B,R,T,l,p)⟫
  have b : Table w τ.Q F (Aggregate π T) := cut_table kp' t c
  refine ⟨F,b.graph ?_ (fun _ _ _ _ _ _ a d => aggregate_unique a d),
    fun _ _ e => ((b.2 _ _).mp e).2.2⟩
  intro l hl
  obtain ⟨p,a⟩ := v₀.aggregate comb hl
  exact ⟨p,v₀.live_aggregate hl a,a⟩

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
