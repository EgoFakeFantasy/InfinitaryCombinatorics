import Formalizations.CHBracket.SelectionRepresentatives

/-!
# Combining representatives into one address

At each slot exactly one component contributes. The union is
therefore aligned over the entire input schedule, even when the
two histories have different earlier first bits.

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

set_predicate Joined_d / selectionJoined_m (F G x u) in S :=
  ⟪∃ a b, rd_entry0_sat_l(x,a,F) ∧ rd_entry0_sat_l(x,b,G) ∧ selectionUnion_sat_l(u,a,b)⟫

theorem joined_unique (Z : S.Models ZFC)
    (v₀ : Labels_d (S := S) k D K α N H n₀ s n X F G)
    (d : Joined_d (S := S) F G x u) (e : Joined_d (S := S) F G x v) : u = v := by
  obtain ⟨_,_,g,h,a⟩ := d
  obtain ⟨_,_,t,l',b⟩ := e
  obtain rfl := fixed Z v₀.2.1.1 g t
  obtain rfl := fixed Z v₀.2.2.1 h l'
  exact union_unique Z a b

theorem joined (Z : S.Models ZFC) (v₀ : Labels_d (S := S) k D K α N H n₀ s n X F G)
    (sx : S.MemberSubset x n) : ∃ u, Joined_d (S := S) F G x u := by
  have zf' := ZFC.models_zf_l Z
  have hx := (v₀.1 _).mpr sx
  obtain ⟨a,_,f⟩ := v₀.2.1.1.2.1 _ hx
  obtain ⟨b,_,g⟩ := v₀.2.2.1.2.1 _ hx
  obtainₛ u,h := ⟪a ∪ b⟫
  exact ⟨u,a,b,f,g,h⟩

theorem joined_input (Z : S.Models ZFC) (v₀ : Labels_d (S := S) k D K α N H n₀ s n X F G)
    (e : Joined_d (S := S) F G x u) : S.MemberSubset x n := by
  obtain ⟨_,_,f,_⟩ := e
  exact (v₀.1 _).mp (coords Z v₀.2.1.1 f).1

theorem aligned_union (h : Coordinates (S := S) w k α K A B)
    (pw : S.IsPowerSetOf N A) (rich : Rich (S := S) w k α D K B H)
    (v₀ : Labels_d (S := S) k D K α N H n₀ s n X F G)
    (e : Joined_d (S := S) F G x u) (g : Joined_d (S := S) F G y v)
    (ik : S.mem i k) (a : Agree_d (S := S) D i x y) :
    Agree_d (S := S) K i u v := by
  obtain ⟨p,q,c,d,f⟩ := e
  obtain ⟨p',q',c',d',f'⟩ := g
  intro j ji r t
  rcases h.ord.compare_eq_l h.z.1 h.cut (coords h.z h.fn t).2 with rfl|l|l
  · obtain rfl := v₀.2.1.2.2 _ _ _ _ c c' (a _ ji)
    exact (h.union_first (rich.tails _ (coords h.z v₀.2.2.1 d).2) f t).trans
      (h.union_first (rich.tails _ (coords h.z v₀.2.2.1 d').2) f' t).symm
  · exact (h.union_tail ((pw _).mp (coords h.z v₀.2.1.1 c).2) f t l).trans
      ((v₀.2.2.2 _ _ _ _ d d' _ ik a _ ji _ t).trans
        (h.union_tail ((pw _).mp (coords h.z v₀.2.1.1 c').2) f' t l).symm)
  exact (h.tail _ _ t l).elim

structure Movement (D K α C a b n l i F G F' G' : S.Domain) : Prop where
  close : ∀ {t x u v}, Trunc_d (S := S) n t x → Joined_d (S := S) F G x u →
    Joined_d (S := S) F' G' t v → Near_d (S := S) l u v
  split : ∀ {t t' x y u v}, Trunc_d (S := S) n t x → Trunc_d (S := S) n t' y →
    Through_d (S := S) D i x y → (¬ S.mem n t) → S.mem n t' →
    Joined_d (S := S) F' G' t u → Joined_d (S := S) F' G' t' v →
      Before_d (S := S) K i u v ∧ (i = α → x = y →
        Pool.Triple_d (S := S) C u v a ∧ Pool.Triple_d (S := S) C v u b)

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
