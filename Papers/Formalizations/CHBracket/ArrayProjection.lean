import Formalizations.CHBracket.ArrayBounds

/-!
# Synchronization is preserved by finite upper bounds

Copy the suffix of an arbitrary leaf from one prefix to another.
Equality of the projected leaf conditions then transfers any bound
at that stage to the entire family.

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

theorem exchange (Z : S.Models ZFC) (nl : S.MemberSubset n l)
    (sy : S.MemberSubset y n) (su : S.MemberSubset u l)
    (t : Trunc_d (S := S) n u x) (d : Agree_d (S := S) K i x y) :
    ∃ v, S.MemberSubset v l ∧ Trunc_d (S := S) n v y ∧ Agree_d (S := S) K i u v := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ v,b := ⟪r ∈ l | r ∈ y ∨ (r ∈ u ∧ ¬ r ∈ n)⟫
  refine ⟨v,fun _ e => ((b _).mp e).1,?_,?_⟩
  · intro r
    refine ⟨fun h => ⟨(b _).mpr ⟨nl _ (sy _ h),.inl h⟩,sy _ h⟩,fun h => ?_⟩
    exact ((b _).mp h.1).2.resolve_right fun m => m.2 h.2
  intro j ji r e
  by_cases rn : S.mem r n
  · have h := (trunc_on t rn).symm.trans (d _ ji _ e)
    exact h.trans ⟨fun m => (b _).mpr ⟨nl _ rn,.inl m⟩,fun m =>
      ((b _).mp m).2.resolve_right fun a => a.2 rn⟩
  exact ⟨fun h => (b _).mpr ⟨su _ h,.inr ⟨h,rn⟩⟩,fun h =>
    (((b _).mp h).2.resolve_left fun a => rn (sy _ a)).1⟩

namespace SplittingTree
variable (v₀ : SplittingTree τ g₀ K T)
include v₀

theorem bound_level (hl : S.mem l w) (nl : n = l ∨ S.mem n l)
    (sy : S.MemberSubset y n) (ik : S.mem i π.k) (e : Agree_d (S := S) K i x y)
    (la : π.Level i a) (v : Bounds π T l n y a) : Bounds π T l n x a := by
  intro u p b t
  obtain ⟨z,sz,h,d⟩ := exchange π.z (v₀.sub hl nl) sy (v₀.point b).2.1 t e
  obtain ⟨q,c⟩ := v₀.node hl sz
  obtain ⟨s,ps⟩ := π.cut (.inr ik) (v₀.condition b)
  have qs := v₀.aligned b c ik d ps
  exact π.trans (v₀.condition b) ps.1.1 la.1 ps.2.1 (qs.2.2 _ la.1 la (v _ _ c h))

theorem merge_projection (hl : S.mem l w) (nl : n = l ∨ S.mem n l)
    (sx : S.MemberSubset x n) (sy : S.MemberSubset y n)
    (m : Merge π T l n x p) (b : Merge π T l n y q)
    (ik : S.mem i π.k) (e : Agree_d (S := S) K i x y) (pa : π.Cut i p a) :
    π.Cut i q a := by
  refine ⟨pa.1,b.2.2 _ pa.1.1 (v₀.bound_level hl nl sx ik (symmetric e) pa.1 ?_),?_⟩
  · exact fun _ _ t h => π.trans (v₀.condition t) m.1 pa.1.1 (m.2.1 _ _ t h) pa.2.1
  intro c hc v qc
  exact pa.2.2 _ hc v (m.2.2 _ hc (v₀.bound_level hl nl sy ik e v
    fun _ _ t h => π.trans (v₀.condition t) b.1 hc (b.2.1 _ _ t h) qc))

theorem same_before (e : Rd_entry_d n i K)
    (t : Trunc_d (S := S) n y x) (sy : S.MemberSubset y m) (sc : S.SuccessorOf m n) :
    Agree_d (S := S) K i x y := by
  intro j ji r d
  by_cases rn : S.mem r n
  · exact trunc_on t rn
  have ne : ¬ S.mem r y := by
    intro a
    obtain rfl := (succ_mem π.z sc (sy _ a)).resolve_left rn
    obtain rfl := fixed π.z v₀.schedule.1 e d
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _ ji
  exact iff_of_false (fun h => rn (trunc_sub t _ h)) ne

end SplittingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
