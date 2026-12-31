import Formalizations.CHBracket.StageTasks
import Formalizations.CHBracket.StagePromote

/-!
# Meeting every local task with one ground condition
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

namespace Readout
variable (v₀ : Readout g₀ α F d₀)
include v₀

theorem agenda (iv : g₀.Intervals) (comb : π.Combines)
    (h : Codes g₀ α F d₀ J) (hc : g₀.Budget C) (hp : π.Has p)
    (start : ∀ i, S.mem i w → (∀ z, ¬ S.mem z i) → Realize g₀ α F d₀ i C p) :
    g₀.Agenda J p C := by
  refine ⟨v₀.hw,hp,hc,?_,?_⟩
  · intro i hi e
    refine (h _ _ _).mpr ⟨hi,hc,hp,?_⟩
    exact fun q hq d => ⟨q,hq,realize_down g₀ v₀.ld (start _ hi e) d,
      π.rebase_refl (.inr v₀.ak) hq⟩
  intro i j _ hj _ q A B hq a b _ f
  obtain ⟨U,u⟩ := realized_set g₀ α F d₀ i A
  obtain ⟨V,v⟩ := realized_set g₀ α F d₀ j B
  have k₀ := ((h _ _ _).mp f).2.2.2
  obtain ⟨r,l,t⟩ := v₀.advance iv comb hj a b hq u v ((complete_iff g₀ u).mp k₀)
  exact ⟨r,l,(h _ _ _).mpr ⟨hj,b,l.2.1,(complete_iff g₀ v).mpr t⟩⟩

theorem visit (iv : g₀.Intervals) (comb : π.Combines) (counted : π.Counted w)
    (fusion : g₀.Fusion) (hc : g₀.Budget C) (hp : π.Has p)
    (start : ∀ i, S.mem i w → (∀ z, ¬ S.mem z i) → Realize g₀ α F d₀ i C p) :
    ∃ r, g₀.Save C p r ∧ ∀ n, S.mem n w →
      ∃ q A, π.Has q ∧ Complete g₀ α F d₀ n A q ∧ π.Le r q := by
  obtain ⟨J,h⟩ := codes g₀ α F d₀
  obtain ⟨r,l,e⟩ := (v₀.agenda iv comb h hc hp start).fuse counted fusion
  refine ⟨r,l,?_⟩
  intro n hn
  obtain ⟨q,A,hq,_,k₀,s⟩ := e _ hn
  exact ⟨q,A,hq,((h _ _ _).mp k₀).2.2.2,s.2.2.1⟩

end Readout
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
