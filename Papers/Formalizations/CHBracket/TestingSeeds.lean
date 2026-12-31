import Formalizations.CHBracket.TestingLocated
import Formalizations.CHBracket.ArrayImages
import Formalizations.CHBracket.SelectionGoodTree
import Formalizations.CHBracket.TestingCoherence

/-!
# Seeds supported on an arbitrary infinite family of tests

Every extension of a seed can be refined into an arbitrarily
long legal history. Every test visible on such a history belongs
to the prescribed family.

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

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

set_predicate Seed_d / testingSeed_m (w α Q V T D R J p U q) in S :=
  ⟪q ∈ Q ∧ rd_entry0_sat_l(q,p,V) ∧
    ∀ n ∈ w, ∀ r ∈ Q, rd_entry0_sat_l(r,q,V) →
      ∃ s ∈ Q, rd_entry0_sat_l(s,r,V) ∧ ∃ m x u, n ∈ m ∧
        testingLegal_sat_l(α,D,R,m,x) ∧ testingUses_sat_l(α,D,R,m,x,U) ∧
        testingLocated_sat_l(T,J,m,x,u) ∧ rd_entry0_sat_l(s,u,V)⟫

abbrev Seed (τ : TailSystem π) (w T D R J p U q) :=
  Seed_d (S := S) w τ.α τ.Q π.R T D R J p U q

structure TestTree (τ : TailSystem π) (g₀ : Grades π w) (H p K T E D R J a b : S.Domain) : Prop where
  tree : ReadingTree τ g₀ H p K T
  program : Program (S := S) w π.k τ.α K E D R
  good : GoodTree (S := S) π.k w τ.α H K T D J a b

namespace TestTree
variable (v₀ : TestTree τ g₀ H p K T E D R J a b)
include v₀

theorem point (h : Located_d (S := S) T J n x q) :
    S.mem n w ∧ S.MemberSubset x n ∧ S.mem q τ.Q := by
  obtain ⟨_,_,e,j⟩ := h
  exact ⟨(v₀.good.pruning.valid e).1,(v₀.good.pruning.valid e).2.1,(v₀.tree.point j).2.2⟩

theorem locate (hn : S.mem n w) (sx : S.MemberSubset x n) :
    ∃ q, Located_d (S := S) T J n x q := by
  obtain ⟨l,u,e⟩ := v₀.good.pruning.get hn sx
  obtain ⟨_,_,hl,su,_⟩ := v₀.good.pruning.valid e
  obtain ⟨q,j⟩ := v₀.tree.node hl su
  exact ⟨q,l,u,e,j⟩

theorem seed (comb : π.Combines) (joins : Joins τ) (fusion : τ.Fusion g₀)
    (sub : S.MemberSubset U E) (inf : ¬ Finite_d (pairing π.z) w U) :
    ∃ q, Seed τ w T D R J p U q := by
  obtain ⟨F,f⟩ := v₀.program.sequence sub inf
  obtain ⟨Z₀,z'⟩ := f.seq.images π.z v₀.tree.omega
  obtain ⟨L,q,h,v,l'⟩ := v₀.tree.force_composite comb joins fusion (f.pruning v₀.program z')
    v₀.good.pruning
  refine ⟨q,v.1,l',?_⟩
  intro n hn r hr rq
  obtain ⟨s,hs,sr,x,l,y,t,e,j,st⟩ := v.2 n hn r hr rq
  obtain ⟨m,u,d,c⟩ := (h _ _ _ _).mp e
  have enc := (z' _ _ _ _).mp d
  obtain ⟨leg,fit⟩ := f.legal v₀.program enc
  exact ⟨s,hs,sr,m,u,t,f.seq.late enc.1,leg,fit,⟨l,y,c,j⟩,st⟩

theorem uses (h : Seed τ w T D R J p U q) (j : Located_d (S := S) T J n x r)
    (hs : S.mem s τ.Q) (sq : π.Le s q) (sr : π.Le s r) :
    Uses_d (S := S) τ.α D R n x U := by
  obtain ⟨hn,_,hr⟩ := v₀.point j
  obtain ⟨u,hu,us,m,y,v,nm,_,d,k',uv⟩ := h.2.2 n hn s hs sq
  have b := π.trans (τ.has hu) (τ.has hs) (τ.has hr) us sr
  have a' := comparable v₀.tree v₀.program.input v₀.good.pruning j k' (.inr nm) (τ.has hu) b uv
  have sub := (v₀.tree.ordinal.mem (v₀.point k').1).transitive.memberSubset nm
  exact fun _ _ g => d _ _ (mark_up (v₀.tree.ordinal.mem hn) sub a' g)

end TestTree

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
