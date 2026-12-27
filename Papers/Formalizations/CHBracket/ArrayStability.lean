import Formalizations.CHBracket.ArrayProtection

/-!
# Stabilization at recurrent coordinates

For any fixed prefix depth and any internal grade there is a single
threshold working for all its histories. The induction is on grades,
using the next scheduled occurrence to gain one protected split.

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

set_predicate Stable_d / arrayStable_m (k w B R L N T i m) in S :=
  ⟪∀ n ∈ w, ∃ r ∈ w, n ∈ r ∧ ∀ l ∈ w, ∀ v ∈ w, r ∈ l → l ∈ v →
    arrayProtected_sat_l(k,B,R,L,N,T,i,m,l,v,n)⟫

abbrev Stable (g₀ : Grades π w) (T i m) :=
  Stable_d (S := S) π.k w π.B π.R π.L g₀.N T i m

theorem succ_nat (Z : S.Models ZFC) (hw : S.IsOmega w) (hn : S.mem n w)
    (sc : S.SuccessorOf m n) : S.mem m w := by
  obtain ⟨l,t,h⟩ := hw.1.2 _ hn
  have e : l = m := Z.1.eq_of_same_members _ _ fun a => (t _).trans (sc _).symm
  exact e ▸ h

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem stable_zero (ei : g₀.Active i) (emp : ∀ z, ¬ S.mem z m) : Stable g₀ T i m := by
  obtain ⟨o,h,ho⟩ := v₀.omega.1.1
  obtain rfl := empty_eq π.z emp h
  intro n hn
  obtain ⟨r,sc,hr⟩ := v₀.omega.1.2 _ hn
  refine ⟨r,hr,sc.predecessor_mem,?_⟩
  intro l hl v _ rl lv _ _ _ _ a b
  have nl := (v₀.ordinal.mem hl).transitive _ rl _ sc.predecessor_mem
  exact g₀.keep_zero ei ho emp a.1 b.1 (v₀.deeper a b hl (.inr nl) (.inr lv))

theorem stable_next (comb : π.Combines) (ei : g₀.Active i)
    (rep : Returns_d (S := S) w K i) (hm : S.mem m w)
    (h : Stable g₀ T i m) (sc : S.SuccessorOf m' m) : Stable g₀ T i m' := by
  intro n hn
  obtain ⟨j,hj,nj,e⟩ := rep _ hn
  obtain ⟨k,s,hk⟩ := v₀.omega.1.2 _ hj
  obtain ⟨r,hr,kr,b⟩ := h _ hk
  have jr := (v₀.ordinal.mem hr).transitive _ kr _ s.predecessor_mem
  have hm' := succ_nat π.z v₀.omega hm sc
  refine ⟨r,hr,(v₀.ordinal.mem hr).transitive _ jr _ nj,?_⟩
  intro l hl v hv rl lv
  have jl := (v₀.ordinal.mem hl).transitive _ rl _ jr
  have p : Protected g₀ T i m' l v j :=
    v₀.lift_protection comb hl hv (.inr lv) jl hk s e (b l hl v hv rl lv)
      fun _ _ _ _ _ _ f g t _ => raise_grade v₀.omega comb ei hm hm' sc f g t
  exact v₀.propagate comb ei hm' hl hv (.inr lv) hj (.inr jl) p (.inr nj)

theorem stable (comb : π.Combines) (ei : g₀.Active i)
    (rep : Returns_d (S := S) w K i) (hm : S.mem m w) : Stable g₀ T i m := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  obtainₛ X,u := ⟪r ∈ w | arrayStable_sat_l(k,w,B,R,L,N,T,i,r)⟫
  exact v₀.omega.induction (Stable g₀ T i) ⟨_,u⟩ (fun _ e => v₀.stable_zero ei e)
    (fun _ c h _ s => v₀.stable_next comb ei rep c h s) _ hm

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
