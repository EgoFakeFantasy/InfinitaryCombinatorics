import Formalizations.CHBracket.StageUniform
import Formalizations.CHBracket.StageActual

/-!
# Protected fusion modulo a generic initial segment

The chain is interpreted from an arbitrary ground table. Only comparisons
modulo the root filter are assumed. The resulting representative preserves
the initial budget in the original order.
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
variable {G₀' : S.Domain → Prop}

theorem Readout.restrict (v₀ : Readout g₀ α F d₀) (h : Subroot π α d₀ a) :
    Readout g₀ α F a :=
  ⟨v₀.hw,v₀.ak,h.1,fun _ t => v₀.choose _ (sub_trans π v₀.ld h t),
    fun _ t => v₀.descend _ (sub_trans π v₀.ld h t),
    fun _ t => v₀.stable _ (sub_trans π v₀.ld h t)⟩

theorem RootFilter.fuse (f₀ : RootFilter π α G₀') (chain : Chain g₀ α G₀' F)
    (iv : g₀.Intervals) (comb : π.Combines) (counted : π.Counted w) (fusion : g₀.Fusion)
    (hc : g₀.Budget C) (back : g₀.BackOf α C) (hn : S.mem n w)
    (hit : Hit π α G₀' F n p)
    (init : ∀ i, g₀.Active i → ¬ S.mem i α →
      ∀ m, S.mem m w → Rd_entry_d i m C → Final g₀ α G₀' F i m n) :
    ∃ r, InTail π α G₀' r ∧ g₀.Save C p r ∧
      ∀ j, S.mem j w → ∀ q, Hit π α G₀' F j q → Below π α G₀' q r := by
  obtain ⟨a,v,x⟩ := f₀.readout chain
  obtain ⟨b,g,y⟩ := f₀.uniform_initial init
  obtain ⟨c,t,z⟩ := hit
  obtain ⟨s,m,as',bs⟩ := f₀.pair _ _ v g
  obtain ⟨d,e,sd,cd⟩ := f₀.pair _ _ m t
  have u := x.restrict (sub_trans π x.ld as' sd)
  have h := steady_down g₀ (f₀.has _ g) y (sub_trans π (f₀.has _ g) bs sd) (fun _ k => k)
  obtain ⟨r,hr,l,o⟩ := f₀.realize_bound u e iv comb counted fusion hc back hn (label_down π z cd) h
  exact ⟨r,hr,l,fun _ hj _ b => f₀.actual_lower hr o hj b⟩

end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
