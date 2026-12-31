import Formalizations.CHBracket.SelectionAlignment

/-!
# First-coordinate representatives and pullback

A history carries a full first address and a full tail. Before
changing one of these two components pull the other back along
the map forgetting the newest bit.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate Heads_d / selectionHeads_m (D α N n₀ s X F) in S :=
  ⟪fn0_sat_l(X,N,F) ∧ (∀ x u, rd_entry0_sat_l(x,u,F) → historyTrunc_sat_l(n₀,u,s)) ∧
    ∀ x u y v, rd_entry0_sat_l(x,u,F) → rd_entry0_sat_l(y,v,F) →
      selectionEqualAt_sat_l(D,α,x,y) → Formula.satisfies_extensionalEq_iff_eq(u,v)⟫

set_predicate Labels_d / selectionLabels_m (k D K α N H n₀ s n X F G) in S :=
  ⟪Formula.satisfies_isPowerSet_iff(X,n) ∧ Heads_d(D,α,N,n₀,s,X,F) ∧
    fn0_sat_l(X,H,G) ∧ selectionAligned_sat_l(k,D,K,G)⟫

set_predicate Pull_d / selectionPull_m (n F t u) in S :=
  ⟪∃ x, historyTrunc_sat_l(n,t,x) ∧ rd_entry0_sat_l(x,u,F)⟫

theorem pull (Z : S.Models ZFC) (pw : S.IsPowerSetOf X n)
    (f : Fn0_d X N F) (Y : S.Domain) :
    ∃ J, Fn0_d Y N J ∧ ∀ t x u, Trunc_d (S := S) n t x → Rd_entry_d t u J → Rd_entry_d x u F := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' Y N
  obtainₛ J,h := ⟪z ∈ V | ∃ t u, kpair0_sat_l(z,t,u) ∧ selectionPull_sat_l(n,F,t,u)⟫
  have q : Table Y N J (Pull_d (S := S) n F) := cut_table kp' v h
  refine ⟨J,q.graph ?_ ?_,?_⟩
  · intro t _
    obtain ⟨x,p⟩ := truncate Z n t
    obtain ⟨u,m,e⟩ := f.2.1 _ ((pw _).mpr (trunc_sub p))
    exact ⟨u,m,x,p,e⟩
  · rintro t _ u _ v _ ⟨x,p,e⟩ ⟨y,r,g⟩
    obtain rfl := prefix_unique Z p r
    exact fixed Z f e g
  intro t x u p e
  obtain ⟨_,_,_,r,g⟩ := (q.2 _ _).mp e
  obtain rfl := prefix_unique Z p r
  exact g

theorem pull_heads (Z : S.Models ZFC) (pw : S.IsPowerSetOf X n)
    (f : Heads_d (S := S) D α N n₀ s X F) (Y : S.Domain) :
    ∃ J, Heads_d (S := S) D α N n₀ s Y J ∧
      ∀ t x u, Trunc_d (S := S) n t x → Rd_entry_d t u J → Rd_entry_d x u F := by
  obtain ⟨J,fn,h⟩ := pull Z pw f.1 Y
  refine ⟨J,⟨fn,?_,?_⟩,h⟩
  · intro t u e
    obtain ⟨x,p⟩ := truncate Z n t
    exact f.2.1 _ _ (h _ _ _ p e)
  intro t u r v a b l
  obtain ⟨x,p⟩ := truncate Z n t
  obtain ⟨y,q⟩ := truncate Z n r
  exact f.2.2 _ _ _ _ (h _ _ _ p a) (h _ _ _ q b) (equal_cut l p q)

theorem pull_tails (Z : S.Models ZFC) (pw : S.IsPowerSetOf X n) (f : Fn0_d X H G)
    (a : Aligned_d (S := S) k D K G) (Y : S.Domain) :
    ∃ J, Fn0_d Y H J ∧ Aligned_d (S := S) k D K J ∧
      ∀ t x u, Trunc_d (S := S) n t x → Rd_entry_d t u J → Rd_entry_d x u G := by
  obtain ⟨J,fn,h⟩ := pull Z pw f Y
  refine ⟨J,fn,?_,h⟩
  intro t u r v b c i ik l
  obtain ⟨x,p⟩ := truncate Z n t
  obtain ⟨y,q⟩ := truncate Z n r
  exact a _ _ _ _ (h _ _ _ p b) (h _ _ _ q c) _ ik (agree_cut l p q)

theorem initial_labels (Z : S.Models ZFC) (pw : S.IsPowerSetOf N A)
    (r : RichSplits Z w k α D K A B C H n₀ s a b) (n : S.Domain) :
    ∃ X F G, Labels_d (S := S) k D K α N H n₀ s n X F G := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtainₛ X,x := ⟪𝒫(n)⟫
  obtain ⟨u,m⟩ := r.rich.inhabited
  obtain ⟨F,t,h⟩ := ZF.exists_constantFunction zf' (pairing Z) (source := X) ((pw _).mpr r.first)
  obtain ⟨G,v,e⟩ := ZF.exists_constantFunction zf' (pairing Z) (source := X) m
  refine ⟨X,F,G,x,⟨fn0_of_function_l kp' t,?_,?_⟩,fn0_of_function_l kp' v,?_⟩
  · intro _ _ l
    rw [((h _ _).mp l).2]
    exact trunc_id r.word
  · exact fun _ _ _ _ c d _ => ((h _ _).mp c).2.trans ((h _ _).mp d).2.symm
  intro _ _ _ _ c d _ _ _
  rw [((e _ _).mp c).2,((e _ _).mp d).2]
  exact fun _ _ _ _ => Iff.rfl

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
