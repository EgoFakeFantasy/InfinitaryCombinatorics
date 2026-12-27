import Formalizations.CHBracket.TestingSeeds

/-!
# Conflicting signs or a rectangle in the fixed palette

For two incomparable legal histories, compare their equally long
prefixes at the shorter level. A tail disagreement has an enabled
test there. A first-axis disagreement already decides both colors.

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

def Conflict (E α D R n x m y : S.Domain) :=
  ∃ c, S.mem c E ∧
    ((Plus_d (S := S) α D R n x c ∧ Minus_d (S := S) α D R m y c) ∨
      (Minus_d (S := S) α D R n x c ∧ Plus_d (S := S) α D R m y c))

theorem conflict_up (o : S.IsOrdinal n) (sub : S.MemberSubset n m)
    (g : Trunc_d (S := S) n y y') (c : Conflict (S := S) E α D R n x n y') :
    Conflict (S := S) E α D R n x m y := by
  obtain ⟨k',h,j⟩ := c
  exact ⟨k',h,j.imp (fun v => ⟨v.1,minus_up o sub g v.2⟩) (fun v => ⟨v.1,plus_up o sub g v.2⟩)⟩

namespace TestTree
variable (v₀ : TestTree τ g₀ H p K T E D R J a b)
include v₀

theorem decisions (j : Located_d (S := S) T J n x q) (h : Located_d (S := S) T J n y r)
    (d : FirstBit_d (S := S) D τ.α x y) :
    Paint_d (S := S) H q r a ∧ Paint_d (S := S) H r q b := by
  obtain ⟨_,_,u,e⟩ := j
  obtain ⟨_,_,v,f⟩ := h
  obtain rfl := v₀.good.pruning.same u v
  obtain ⟨⟨_,_,_,m,o,l⟩,_,_,_,m',o',l'⟩ := v₀.good.colors u v d
  obtain rfl := v₀.tree.only e m
  obtain rfl := v₀.tree.only f o
  obtain rfl := v₀.tree.only f m'
  obtain rfl := v₀.tree.only e o'
  exact ⟨l,l'⟩

theorem dichotomy (j : Located_d (S := S) T J n x q) (h : Located_d (S := S) T J n y r)
    (u : Legal_d (S := S) τ.α D R n x) (v : Legal_d (S := S) τ.α D R n y) (ne : x ≠ y) :
    Conflict (S := S) E τ.α D R n x n y ∨
    Paint_d (S := S) H q r a ∨ Paint_d (S := S) H q r b := by
  obtain ⟨hn,sx,_⟩ := v₀.point j
  have sy := (v₀.point h).2.1
  obtain ⟨i,d⟩ := first_bit π.z v₀.tree.ordinal v₀.program.input.fn hn sx sy ne
  by_cases e : i = τ.α
  · subst i
    exact .inr (d.imp (fun b' => (v₀.decisions j h b').1) (fun b' => (v₀.decisions h j b').2))
  left
  rcases d with g|g
  · obtain ⟨c,m,t⟩ := tail_opposite v₀.program sy v g e
    exact ⟨c,m,.inr t⟩
  obtain ⟨c,m,l,t⟩ := tail_opposite v₀.program sx u g e
  exact ⟨c,m,.inl ⟨t,l⟩⟩

theorem divergence (sq : Square (S := S) τ.Q π.R B V)
    (part : Partition_d (S := S) d B V H)
    (j : Located_d (S := S) T J n x q) (h : Located_d (S := S) T J m y r)
    (u : Legal_d (S := S) τ.α D R n x) (v : Legal_d (S := S) τ.α D R m y)
    (nm : n = m ∨ S.mem n m) (ne : ¬ Trunc_d (S := S) n y x) :
    Conflict (S := S) E τ.α D R n x m y ∨
    Paint_d (S := S) H q r a ∨ Paint_d (S := S) H q r b := by
  obtain ⟨hn,_,hq⟩ := v₀.point j
  obtain ⟨hm,_,hr⟩ := v₀.point h
  have o := v₀.tree.ordinal.mem hn
  have sm : S.MemberSubset n m := by
    rcases nm with rfl|l
    · exact fun _ h' => h'
    exact (v₀.tree.ordinal.mem hm).transitive.memberSubset l
  obtain ⟨y',g⟩ := truncate π.z n y
  obtain ⟨r',h'⟩ := v₀.locate hn (trunc_sub g)
  have rr := descends v₀.tree v₀.good.pruning h' h nm g
  have bad : x ≠ y' := by rintro rfl; exact ne g
  rcases v₀.dichotomy j h' u (legal_cut o sm g v) bad with c|c|c
  · exact .inl (conflict_up o sm g c)
  · exact .inr (.inl (downward π.z sq part c hq hr (π.refl (τ.has hq)) rr))
  exact .inr (.inr (downward π.z sq part c hq hr (π.refl (τ.has hq)) rr))

end TestTree

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
