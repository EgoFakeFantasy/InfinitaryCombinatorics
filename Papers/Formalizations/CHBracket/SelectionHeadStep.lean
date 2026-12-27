import Formalizations.CHBracket.SelectionHeadPicks

/-!
# The first-coordinate step

Only the first-coordinate bits determine the new first address.
The two colors hold on every old tail, including both directed
rectangles at siblings.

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

structure HeadStep (D K α N C a b n₀ s n l Y F G J : S.Domain) : Prop where
  heads : Heads_d (S := S) D α N n₀ s Y J
  close : ∀ {t x u v}, Trunc_d (S := S) n t x → Rd_entry_d x u F →
    Rd_entry_d t v J → Near_d (S := S) l u v
  split : ∀ {t t' x y u v}, Trunc_d (S := S) n t x → Trunc_d (S := S) n t' y →
    EqualAt_d (S := S) D α x y → (¬ S.mem n t) → S.mem n t' →
    Rd_entry_d t u J → Rd_entry_d t' v J →
      Before_d (S := S) K α u v ∧ ∀ h r, Rd_entry_d h r G → Both_d (S := S) C u v r a b

theorem head_step (Z : S.Models ZFC) (pw : S.IsPowerSetOf N A)
    (r : RichSplits Z w k α D K A B C H n₀ s a b)
    (hn : S.mem n w) (hl : S.mem l w) (sm : S.MemberSubset n₀ l)
    (f : Labels_d (S := S) k D K α N H n₀ s n X F G) (j : Rd_entry_d n α D)
    (Y : S.Domain) : ∃ J, HeadStep (S := S) D K α N C a b n₀ s n l Y F G J := by
  obtain ⟨R,c⟩ := choose_heads Z pw r hn hl sm f
  have a' := f.2.1
  obtain ⟨J,fn,t⟩ := c.assemble Z f.1 a'.1 Y
  have exists_old {x y} (p : Trunc_d (S := S) n y x) : ∃ u, Rd_entry_d x u F := by
    obtain ⟨u,_,e⟩ := a'.1.2.1 _ ((f.1 _).mpr (trunc_sub p))
    exact ⟨u,e⟩
  have share {x y z r'} (p : Trunc_d (S := S) n y x) (q : Trunc_d (S := S) n r' z)
      (b' : EqualAt_d (S := S) D α x z) : ∃ u, Rd_entry_d x u F ∧ Rd_entry_d z u F := by
    obtain ⟨u,e⟩ := exists_old p
    obtain ⟨v,g⟩ := exists_old q
    obtain rfl := a'.2.2 _ _ _ _ e g b'
    exact ⟨u,e,g⟩
  refine ⟨J,⟨fn,?_,?_⟩,fun p e d => c.close Z a'.1 p e (t _ _ d),?_⟩
  · intro x u d
    obtain ⟨y,p⟩ := truncate Z n x
    obtain ⟨v,e⟩ := exists_old p
    have h := c.close Z a'.1 p e (t _ _ d)
    exact near_trunc (fun _ m => h _ (sm _ m)) (a'.2.1 _ _ e)
  · intro x u y v d e b'
    obtain ⟨_,p⟩ := truncate Z n x
    obtain ⟨_,q⟩ := truncate Z n y
    obtain ⟨_,g,h⟩ := share p q (equal_cut b' p q)
    exact c.same Z a'.1 p g q h (t _ _ d) (t _ _ e) (b' _ j)
  intro x y x' y' u v p q b' hx hy d e
  obtain ⟨_,g,h⟩ := share p q b'
  exact c.opposite Z a'.1 p g q h (t _ _ d) (t _ _ e) hx hy

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
