import Formalizations.CHBracket.TestingSignals

/-!
# Coherence and the first mismatch of finite histories

Signals persist under extension. At a first disagreement in time
on a tail slot, the preceding flag is common and the data bits
give opposite signs for a single test.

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

theorem mark_up (o : S.IsOrdinal l) (sub : S.MemberSubset l m)
    (p : Trunc_d (S := S) l v y) (h : Mark_d (S := S) α D R l y t c) :
    Mark_d (S := S) α D R m v t c := by
  obtain ⟨tl,e,g,r,hr,sc⟩ := h
  exact ⟨sub _ tl,e,g,r,(trunc_on p (o.transitive _ tl _ sc.predecessor_mem)).mp hr,sc⟩

theorem plus_up (o : S.IsOrdinal l) (sub : S.MemberSubset l m)
    (p : Trunc_d (S := S) l v y) (h : Plus_d (S := S) α D R l y c) :
    Plus_d (S := S) α D R m v c := by
  obtain ⟨t,e,h⟩ := h
  exact ⟨t,mark_up o sub p e,(trunc_on p e.1).mp h⟩

theorem minus_up (o : S.IsOrdinal l) (sub : S.MemberSubset l m)
    (p : Trunc_d (S := S) l v y) (h : Minus_d (S := S) α D R l y c) :
    Minus_d (S := S) α D R m v c := by
  obtain ⟨t,e,h⟩ := h
  exact ⟨t,mark_up o sub p e,mt (trunc_on p e.1).mpr h⟩

theorem legal_cut (o : S.IsOrdinal l) (sub : S.MemberSubset l m)
    (p : Trunc_d (S := S) l v y) (h : Legal_d (S := S) α D R m v) :
    Legal_d (S := S) α D R l y := by
  refine ⟨?_,fun _ a b => h.2 _ (plus_up o sub p a) (minus_up o sub p b)⟩
  intro t m' ne
  obtain ⟨tv,tl⟩ := (p _).mp m'
  obtain ⟨c,_,_,g,r,hr,sc⟩ := h.1 _ tv ne
  exact ⟨c,tl,ne,g,r,(p _).mpr ⟨hr,o.transitive _ tl _ sc.predecessor_mem⟩,sc⟩

theorem first_bit (Z : S.Models ZFC) (ow : S.IsOrdinal w) (f : Fn0_d w k D) (hn : S.mem n w)
    (sx : S.MemberSubset x n) (sy : S.MemberSubset y n) (ne : x ≠ y) :
    ∃ i, FirstBit_d (S := S) D i x y ∨ FirstBit_d (S := S) D i y x := by
  have diff : ∃ r, S.mem r n ∧ ¬ (S.mem r x ↔ S.mem r y) := by
    by_contra h
    apply ne
    apply Z.1.eq_of_same_members
    intro r
    by_cases b : S.mem r n
    · exact by_contra (fun m => h ⟨r,b,m⟩)
    exact iff_of_false (fun l' => b (sx _ l')) (fun l' => b (sy _ l'))
  obtain ⟨r,_,rn,p,q,b⟩ := earliest Z (ow.mem hn) diff
  obtain ⟨i,_,e⟩ := f.2.1 _ (ow.transitive _ hn _ rn)
  have l' := near_trans (near_of p) (near_symm (near_of q))
  by_cases h : S.mem r x
  · exact ⟨i,.inr ⟨r,e,fun m => b (iff_of_true h m),h,near_symm l'⟩⟩
  exact ⟨i,.inl ⟨r,e,h,by_contra (fun m => b (iff_of_false h m)),l'⟩⟩

theorem tail_opposite (p₀ : Program (S := S) w k α K E D R)
    (sy : S.MemberSubset y n) (h : Legal_d (S := S) α D R n y)
    (b : FirstBit_d (S := S) D i x y) (ne : i ≠ α) :
    ∃ c, S.mem c E ∧ Minus_d (S := S) α D R n x c ∧ Plus_d (S := S) α D R n y c := by
  obtain ⟨r,d,hx,hy,g⟩ := b
  have no : ¬ Rd_entry_d r α D := fun e => ne (fixed p₀.z p₀.input.fn d e)
  obtain ⟨c,m⟩ := h.1 _ hy no
  obtain ⟨_,_,⟨j,u⟩,s,l',sc⟩ := m
  have v := (g _ sc.predecessor_mem).mpr l'
  exact ⟨c,(p₀.jobs.valid u).2.2,⟨r,⟨sy _ hy,no,⟨j,u⟩,s,v,sc⟩,hx⟩,
    r,⟨sy _ hy,no,⟨j,u⟩,s,l',sc⟩,hy⟩

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
