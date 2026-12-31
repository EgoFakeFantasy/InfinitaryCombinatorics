import Formalizations.CHBracket.SelectionJoined
import Formalizations.CHBracket.SelectionTailStep
import Formalizations.CHBracket.SelectionHeadStep

/-!
# Moving all addresses to the next input level

The first and tail steps have a common output contract. They keep
all previous finite bits and realize every newly required orientation.
For a first-coordinate split they also give both colors on siblings.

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

theorem first_movement (Z : S.Models ZFC) (pw : S.IsPowerSetOf N A)
    (r : RichSplits Z w k α D K A B C H n₀ s a b)
    (hn : S.mem n w) (hl : S.mem l w) (sm : S.MemberSubset n₀ l)
    (f : Labels_d (S := S) k D K α N H n₀ s n X F G)
    (e : Rd_entry_d n α D) (m : S.Domain) :
    ∃ Y J L, Labels_d (S := S) k D K α N H n₀ s m Y J L ∧
      Movement (S := S) D K α C a b n l α F G J L := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ Y,pow := ⟪𝒫(m)⟫
  obtain ⟨J,g⟩ := head_step Z pw r hn hl sm f e Y
  obtain ⟨L,t,d,h⟩ := pull_tails Z f.1 f.2.2.1 f.2.2.2 Y
  refine ⟨Y,J,L,⟨pow,g.heads,t,d⟩,?_,?_⟩
  · rintro _ _ _ _ p ⟨_,_,j,k',v⟩ ⟨_,_,j',k'',v'⟩
    obtain rfl := fixed Z f.2.2.1 k' (h _ _ _ p k'')
    exact near_union (g.close p j j') (fun _ _ => Iff.rfl) v v'
  rintro y y' x x' u v p q thr hy hy' ⟨_,_,j,k',t'⟩ ⟨_,_,j',k'',t''⟩
  obtain ⟨o,c⟩ := g.split p q thr.2 hy hy' j j'
  refine ⟨before_transport o ?_ ?_,?_⟩
  · exact fun _ l' => (r.co.union_first (r.rich.tails _ (coords Z t k').2) t' l').symm
  · exact fun _ l' => (r.co.union_first (r.rich.tails _ (coords Z t k'').2) t'' l').symm
  rintro _ rfl
  have i' := h _ _ _ p k'
  obtain rfl := fixed Z f.2.2.1 i' (h _ _ _ q k'')
  obtain ⟨_,_,d',d'',a'⟩ := c _ _ i'
  obtain rfl := union_unique Z t' d'
  obtain rfl := union_unique Z t'' d''
  exact a'

theorem tail_movement (Z : S.Models ZFC) (pw : S.IsPowerSetOf N A)
    (r : RichSplits Z w k α D K A B C H n₀ s a b)
    (hn : S.mem n w) (hl : S.mem l w)
    (f : Labels_d (S := S) k D K α N H n₀ s n X F G)
    (e : Rd_entry_d n i D) (ai : S.mem α i) (u : Rd_entry_d r₀ i K)
    (jk : S.mem j k) (sc : S.SuccessorOf j i) (m : S.Domain) :
    ∃ Y J L, Labels_d (S := S) k D K α N H n₀ s m Y J L ∧
      Movement (S := S) D K α C a b n l i F G J L := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ Y,pow := ⟪𝒫(m)⟫
  obtain ⟨L,t⟩ := tail_step r.co r.rich hn hl ai u jk sc e f.1 f.2.2.1 f.2.2.2 Y
  obtain ⟨J,d,h⟩ := pull_heads Z f.1 f.2.1 Y
  refine ⟨Y,J,L,⟨pow,d,t.fn,t.aligned⟩,?_,?_⟩
  · rintro _ _ _ _ p ⟨_,_,j,k',v⟩ ⟨_,_,j',k'',v'⟩
    obtain rfl := fixed Z f.2.1.1 j (h _ _ _ p j')
    exact near_union (fun _ _ => Iff.rfl) (t.close p k' k'') v v'
  rintro y y' x x' v v' p q thr hy hy' ⟨_,_,j',k',t'⟩ ⟨_,_,j'',k'',t''⟩
  refine ⟨before_transport (t.split p q thr hy hy' k' k'') ?_ ?_,?_⟩
  · exact fun _ l' => (r.co.union_tail ((pw _).mp (coords Z d.1 j').2) t' l' ai).symm
  · exact fun _ l' => (r.co.union_tail ((pw _).mp (coords Z d.1 j'').2) t'' l' ai).symm
  rintro rfl
  exact (KP.mem_irrefl_d (ZF.modelsKP zf') _ ai).elim

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
