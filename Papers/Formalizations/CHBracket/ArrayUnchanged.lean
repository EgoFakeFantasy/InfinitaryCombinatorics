import Formalizations.CHBracket.ArrayStability

/-!
# Coordinates outside the union of the supports

A leaf with no change preserves every grade relative to every
weaker condition. This conclusion passes through binary joins at
other coordinates and thus holds also at the root of the finite tree.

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

set_predicate Preserved_d / arrayPreserved_m (k B R L N T i m l n) in S :=
  ⟪∀ x, x ⊆ n → ∀ q, arrayMerge_sat_l(B,R,T,l,n,x,q) → ∀ p ∈ B,
    rd_entry0_sat_l(q,p,R) → keepsAt_sat_l(k,B,R,L,N,i,m,p,q)⟫

abbrev Preserved (g₀ : Grades π w) (T i m l n) :=
  Preserved_d (S := S) π.k π.B π.R π.L g₀.N T i m l n

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem absent (comb : π.Combines) (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (no : ¬ Returns_d (S := S) w K i) (hm : S.mem m w) (hl : S.mem l w)
    (nl : n = l ∨ S.mem n l) : Preserved g₀ T i m l n := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  obtainₛ X,u := ⟪r ∈ l | ¬ arrayPreserved_sat_l(k,B,R,L,N,T,i,m,l,r)⟫
  refine backward π.z v₀.omega hl (Preserved g₀ T i m l) ⟨_,u⟩ ?_ ?_ nl
  · intro x sx q b p hp qp
    exact g₀.no_change ei hm hp b.1 qp
      fun c => no (v₀.changes (v₀.leaf_value hl sx b) ei ia c)
  intro r j rl hj sc h x sx q b p hp qp
  obtain ⟨a,ea,e⟩ := v₀.schedule.1.2.1 r (v₀.ordinal.transitive _ hl _ rl)
  have ne : a ≠ i := by
    rintro rfl
    exact no (v₀.repeats e)
  obtain ⟨y,sy,t,w'⟩ := add_bit π.z sc sx
  obtain ⟨s,v,g,d,f,o⟩ := v₀.merge_children comb hl hj (v₀.after hl rl hj sc) sc e t sy w' b
  exact unrelated ei ea ne hm hp f qp
    (h x (fun _ c => succ_sub sc _ (sx _ c)) _ g _ hp (π.trans g.1 b.1 hp o.1.1 qp))
    (h y sy _ d _ hp (π.trans d.1 b.1 hp o.1.2.1 qp))

theorem stable_aggregate (comb : π.Combines) (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (hm : S.mem m w) :
    ∃ l, S.mem l w ∧ ∀ v, S.mem v w → S.mem l v →
      ∀ p q, Aggregate π T l p → Aggregate π T v q → g₀.KeepsAt i m p q := by
  obtain ⟨o,emp,ho⟩ := v₀.omega.1.1
  by_cases rep : Returns_d (S := S) w K i
  · obtain ⟨r,hr,_,b⟩ := v₀.stable comb ei rep hm o ho
    obtain ⟨l,s,hl⟩ := v₀.omega.1.2 _ hr
    exact ⟨l,hl,fun _ hv lv _ _ a d => b _ hl _ hv s.predecessor_mem lv o
      (fun _ e => e) _ _ (aggregate_at emp a) (aggregate_at emp d)⟩
  refine ⟨o,ho,?_⟩
  intro v hv ov p q d a
  exact v₀.absent comb ei ia rep hm hv (.inr ov) o (fun _ e => e)
    _ (aggregate_at emp a) _ (aggregate_at emp d).1 (v₀.decreasing ho (.inr ov) d a)

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
