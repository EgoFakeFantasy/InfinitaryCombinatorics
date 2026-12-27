import Formalizations.CHBracket.SelectionChoices

/-!
# Assembling the chosen sides of a tail split

A later history selects the graph at its old fibre and the side
specified by its last bit.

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

namespace Choices
variable (c₁ : Choices (S := S) X k D K i l H G R)
include c₁

theorem value (Z : S.Models ZFC) (pow : S.IsPowerSetOf X n) (t : S.Domain) :
    ∃ y, S.mem y H ∧ Pick_d (S := S) n X D i R t y := by
  obtain ⟨x,p⟩ := truncate Z n t
  have hx := (pow _).mpr (trunc_sub p)
  obtain ⟨U,b⟩ := fibre Z X D i x
  obtain ⟨z,e,F,J,g,a,d,_⟩ := c₁.get hx b
  have m := (b _).mpr ⟨hx,same_through _ _ _⟩
  by_cases h : S.mem n t
  · obtain ⟨y,v,q⟩ := d.1.2.1 _ m
    exact ⟨y,v,x,U,z,F,J,p,b,e,g,fun u => (u h).elim,fun _ => q⟩
  obtain ⟨y,v,q⟩ := a.1.2.1 _ m
  exact ⟨y,v,x,U,z,F,J,p,b,e,g,fun _ => q,fun u => (h u).elim⟩

theorem side (Z : S.Models ZFC) (pow : S.IsPowerSetOf X n)
    (p : Trunc_d (S := S) n t x) :
    ∃ F U, Side_d (S := S) k D K i l H G U F ∧
    ∀ t' x' u, Trunc_d (S := S) n t' x' → Through_d (S := S) D i x x' →
      (S.mem n t ↔ S.mem n t') → Pick_d (S := S) n X D i R t' u → Rd_entry_d x' u F := by
  obtain ⟨U,b⟩ := fibre Z X D i x
  obtain ⟨z,e,F,J,g,a,d,_⟩ := c₁.get ((pow _).mpr (trunc_sub p)) b
  have read : ∀ t' x' u, Trunc_d (S := S) n t' x' → Through_d (S := S) D i x x' →
      Pick_d (S := S) n X D i R t' u →
      (¬ S.mem n t' → Rd_entry_d x' u F) ∧ (S.mem n t' → Rd_entry_d x' u J) := by
    intro t' x' u p' thr h
    obtain ⟨V,v⟩ := fibre Z X D i x'
    obtain rfl := fibre_eq Z b v thr
    exact c₁.pick Z p' v e g h
  by_cases h : S.mem n t
  · exact ⟨J,U,d,fun _ _ _ p' thr bit l => (read _ _ _ p' thr l).2 (bit.mp h)⟩
  exact ⟨F,U,a,fun _ _ _ p' thr bit l => (read _ _ _ p' thr l).1 (mt bit.mpr h)⟩

theorem separates (Z : S.Models ZFC) (pow : S.IsPowerSetOf X n)
    (p : Trunc_d (S := S) n t x) (q : Trunc_d (S := S) n s y)
    (thr : Through_d (S := S) D i x y) (ht : ¬ S.mem n t) (hs : S.mem n s)
    (a : Pick_d (S := S) n X D i R t u) (b : Pick_d (S := S) n X D i R s v) :
    Before_d (S := S) K i u v := by
  obtain ⟨U,f⟩ := fibre Z X D i x
  obtain ⟨V,g⟩ := fibre Z X D i y
  obtain rfl := fibre_eq Z f g thr
  obtain ⟨z,e,F,J,l',_,_,h⟩ := c₁.get ((pow _).mpr (trunc_sub p)) f
  exact h _ _ _ _ ((c₁.pick Z p f e l' a).1 ht) ((c₁.pick Z q g e l' b).2 hs)

theorem extends_old (Z : S.Models ZFC) (pow : S.IsPowerSetOf X n)
    (p : Trunc_d (S := S) n t x) (a : Rd_entry_d x u G)
    (b : Pick_d (S := S) n X D i R t v) :
    Near_d (S := S) l u v ∧ Agree_d (S := S) K i u v := by
  obtain ⟨_,_,f,r⟩ := c₁.side Z pow p
  exact f.2.2 _ _ _ a (r _ _ _ p (same_through _ _ _) Iff.rfl b)

theorem assemble (Z : S.Models ZFC) (pow : S.IsPowerSetOf X n) (Y : S.Domain) :
    ∃ J, Fn0_d Y H J ∧ ∀ t u, Rd_entry_d t u J → Pick_d (S := S) n X D i R t u := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' Y H
  obtainₛ J,h := ⟪z ∈ V | ∃ t u, kpair0_sat_l(z,t,u) ∧ selectionPick_sat_l(n,X,D,i,R,t,u)⟫
  have q : Table Y H J (Pick_d (S := S) n X D i R) := cut_table kp' v h
  refine ⟨J,q.graph (fun t _ => c₁.value Z pow t) ?_,fun _ _ a => ((q.2 _ _).mp a).2.2⟩
  intro t _ u _ r _ a b
  obtain ⟨x,p⟩ := truncate Z n t
  obtain ⟨_,_,f,m⟩ := c₁.side Z pow p
  exact fixed Z f.1 (m _ _ _ p (same_through _ _ _) Iff.rfl a)
    (m _ _ _ p (same_through _ _ _) Iff.rfl b)

end Choices

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
