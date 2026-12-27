import Formalizations.CHBracket.SelectionPicks

/-!
# The synchronized tail step

Within a fibre, a comparison above the new axis uses a single
chosen side. Comparisons at or below the axis only see the unchanged
part of the original configuration.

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

theorem Choices.aligned (Z : S.Models ZFC) (c₁ : Choices (S := S) X k D K i l H G R)
    (o : S.IsOrdinal k) (ik : S.mem i k) (e : Rd_entry_d n i D)
    (pow : S.IsPowerSetOf X n) (fn : Fn0_d X H G) (a : Aligned_d (S := S) k D K G)
    (d : ∀ t u, Rd_entry_d t u J → Pick_d (S := S) n X D i R t u) :
    Aligned_d (S := S) k D K J := by
  intro t u s v m r j jk g
  obtain ⟨x,p⟩ := truncate Z n t
  obtain ⟨y,q⟩ := truncate Z n s
  have h := agree_cut g p q
  by_cases ij : S.mem i j
  · obtain ⟨_,_,f,c⟩ := c₁.side Z pow p
    exact f.2.1 _ _ _ _ (c _ _ _ p (same_through _ _ _) Iff.rfl (d _ _ m))
      (c _ _ _ q (through_earlier (o.mem jk) ij h) (g _ ij _ e) (d _ _ r)) _ jk h
  obtain ⟨u',_,t'⟩ := fn.2.1 _ ((pow _).mpr (trunc_sub p))
  obtain ⟨v',_,s'⟩ := fn.2.1 _ ((pow _).mpr (trunc_sub q))
  have sm : S.MemberSubset j i := by
    rcases o.compare_eq_l Z.1 jk ik with rfl|ji|ji
    · exact fun _ l => l
    · exact (o.mem ik).transitive.memberSubset ji
    exact (ij ji).elim
  have left := (c₁.extends_old Z pow p t' (d _ _ m)).2
  have right := (c₁.extends_old Z pow q s' (d _ _ r)).2
  exact combine (fun _ l => symmetric left _ (sm _ l))
    (combine (a _ _ _ _ t' s' _ jk h) (fun _ l => right _ (sm _ l)))

structure TailStep (k D K H n l i Y G J : S.Domain) : Prop where
  fn : Fn0_d Y H J
  aligned : Aligned_d (S := S) k D K J
  close : ∀ {t x u v}, Trunc_d (S := S) n t x → Rd_entry_d x u G →
    Rd_entry_d t v J → Near_d (S := S) l u v
  split : ∀ {t s x y u v}, Trunc_d (S := S) n t x → Trunc_d (S := S) n s y →
    Through_d (S := S) D i x y → (¬ S.mem n t) → S.mem n s →
    Rd_entry_d t u J → Rd_entry_d s v J → Before_d (S := S) K i u v

theorem tail_step (h : Coordinates (S := S) w k α K A B)
    (rich : Rich (S := S) w k α D K B H)
    (hn : S.mem n w) (hl : S.mem l w) (ai : S.mem α i) (e : Rd_entry_d r i K)
    (jk : S.mem j k) (sc : S.SuccessorOf j i) (u : Rd_entry_d n i D)
    (pow : S.IsPowerSetOf X n) (fn : Fn0_d X H G) (a : Aligned_d (S := S) k D K G)
    (Y : S.Domain) : ∃ J, TailStep (S := S) k D K H n l i Y G J := by
  obtain ⟨R,c⟩ := choose_copies h.z h.ow h.fn rich hn hl ai e jk sc pow fn a
  obtain ⟨J,f,d⟩ := c.assemble h.z pow Y
  exact ⟨J,f,c.aligned h.z h.ord (coords h.z h.fn e).2 u pow fn a d,
    fun p a' b => (c.extends_old h.z pow p a' (d _ _ b)).1,
    fun p q g b t r s => c.separates h.z pow p q g b t (d _ _ r) (d _ _ s)⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
