import Formalizations.CHBracket.ArrayCopy
import Formalizations.CHBracket.ArrayDivergence

/-!
# Pullback of a reading tree by an ordered pruning

All selected nodes inherit projection coherence. At a sibling pair,
the first differing bit in the corresponding host coordinate supplies
a common fork even when larger coordinates diverged earlier in time.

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

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

theorem subtree (h : Pruning (S := S) π.k w D K Z₀) (c : Copied_d (S := S) T Z₀ A)
    (s : Schedule τ g₀ w D) (rep : ∀ n i, Rd_entry_d n i D → Returns_d (S := S) w D i)
    (covers : ∀ n i, Rd_entry_d n i K → Returns_d (S := S) w D i) :
    SplittingTree τ g₀ D A := by
  refine ⟨v₀.omega,s,?_,?_,?_,?_,?_,?_,fun e => rep _ _ e,?_⟩
  · intro n x q b
    obtain ⟨_,_,m,u⟩ := (c _ _ _).mp b
    exact ⟨(h.valid m).1,(h.valid m).2.1,(v₀.point u).2.2⟩
  · intro n x hn sx
    obtain ⟨l,y,t⟩ := h.get hn sx
    obtain ⟨q,v⟩ := v₀.node (h.valid t).2.2.1 (h.valid t).2.2.2.1
    exact ⟨q,(c _ _ _).mpr ⟨_,_,t,v⟩⟩
  · intro n x q r b d
    obtain ⟨_,_,m,u⟩ := (c _ _ _).mp b
    obtain ⟨_,_,l,v⟩ := (c _ _ _).mp d
    obtain ⟨rfl,rfl⟩ := h.unique m l
    exact v₀.only u v
  · intro n x q m y r b d le t
    obtain ⟨_,_,a,u⟩ := (c _ _ _).mp b
    obtain ⟨_,_,l,v⟩ := (c _ _ _).mp d
    rcases le with rfl|nm
    · obtain rfl := prefix_unique π.z t (trunc_id (h.valid l).2.1)
      obtain ⟨rfl,rfl⟩ := h.unique a l
      obtain rfl := v₀.only u v
      exact π.refl (v₀.condition u)
    exact v₀.lower u v (.inr (h.grows a l nm).1) ((h.grows a l nm).2 t)
  · intro n x q y r i z b d ik g e
    obtain ⟨_,_,a,u⟩ := (c _ _ _).mp b
    obtain ⟨_,_,l,v⟩ := (c _ _ _).mp d
    obtain rfl := h.same a l
    exact v₀.aligned u v ik (h.aligned a l ik g) e
  · intro n m i x y q r sc e b d t ny
    obtain ⟨_,_,a,u⟩ := (c _ _ _).mp b
    obtain ⟨_,_,l,v⟩ := (c _ _ _).mp d
    obtain rfl := h.same a l
    have ik := g₀.below (coords π.z s.1 e).2
    have g : Agree_d (S := S) D i x y := by
      intro j ji b' j'
      by_cases rn : S.mem b' n
      · exact trunc_on t rn
      have ne : ¬ S.mem b' y := by
        intro z
        obtain rfl := (succ_mem π.z sc ((h.valid l).2.1 _ z)).resolve_left rn
        obtain rfl := fixed π.z s.1 e j'
        exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _ ji
      exact iff_of_false (fun z => rn (trunc_sub t _ z)) ne
    have o : Before_d (S := S) D i x y :=
      ⟨n,e,no_bit π.z (trunc_sub t),ny,fun _ j _ => trunc_on t j⟩
    exact v₀.divergence u v (h.aligned a l ik g) (h.before a l ik g o)
  intro n x q i b ei ia change
  obtain ⟨_,_,_,u⟩ := (c _ _ _).mp b
  obtain ⟨r,_,hr⟩ := v₀.omega.1.1
  obtain ⟨l,_,_,e⟩ := v₀.changes u ei ia change _ hr
  exact covers l _ e

theorem prune (h : Pruning (S := S) π.k w K K Z₀) :
    ∃ A, Copied_d (S := S) T Z₀ A ∧ SplittingTree τ g₀ K A := by
  obtain ⟨A,c⟩ := v₀.copy h
  exact ⟨A,c,v₀.subtree h c v₀.schedule (fun _ _ e => v₀.repeats e)
    (fun _ _ e => v₀.repeats e)⟩

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
