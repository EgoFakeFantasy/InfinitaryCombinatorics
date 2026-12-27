import Formalizations.CHBracket.FrontCombine

/-!
# Persistence of the terminal test under protected strengthening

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

namespace TailSystem
variable (τ : TailSystem π)

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Persistent_d / frontPersistent_m (k w B R L E M N α G Q A D C) in S using I :=
  ⟪∀ p ∈ Q, ∀ s ∈ Q, frontGrowth_sat_l(k,w,B,R,L,E,M,α,G,A,D,C,p) →
    saveGrades_sat_l(k,w,B,R,L,E,N,C,p,s) → frontGrowth_sat_l(k,w,B,R,L,E,M,α,G,A,D,C,s)⟫

abbrev Persistent (g₀ : Grades π w) (A D C) :=
  Persistent_d (pairing π.z) π.k w π.B π.R π.L g₀.E g₀.M g₀.N τ.α τ.G τ.Q A D C

theorem growth_split (hw : S.IsOmega w) (f : g₀.Budget A) (back : g₀.BackOf τ.α A)
    (e : τ.Growth g₀ A D C p) (peel : g₀.Peel C H i m n) :
    ∃ q r, g₀.Fork i p q r ∧ τ.Growth g₀ A D H q ∧ τ.Growth g₀ A D H r := by
  obtain ⟨a,g,U,u,x⟩ := e
  obtain ⟨q,r,h,y,z⟩ := (g₀.branches hw τ.cut f back u).children x peel
  exact ⟨q,r,h,⟨a,g,U,u,y⟩,a,g,U,u,z⟩

def Down (D : S.Domain) :=
  ∀ p, S.mem p τ.Q → S.mem p D → ∀ q, S.mem q τ.Q → π.Le q p → S.mem q D

theorem persist (hw : S.IsOmega w) (iv : g₀.Intervals)
    (f : g₀.Budget A) (back : g₀.BackOf τ.α A) (op : τ.Down D)
    (sub : S.MemberSubset C A) (mask : g₀.Mask C) : τ.Persistent g₀ A D C := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let E := g₀.E
  let M := g₀.M
  let N := g₀.N
  let α := τ.α
  let G := τ.G
  let Q := τ.Q
  refine g₀.mask_induction hw (P₀ := τ.Persistent g₀ A D) mask
    (ZF.finite_subset_l _ zf' f.2 sub) ?_ ?_ ?_
  · intro X
    obtainₛ Y,y := ⟪H ∈ X | ¬ frontPersistent_sat_l(k,w,B,R,L,E,M,N,α,G,Q,A,D,H)⟫
      using (pairing π.z)
    exact ⟨Y,y⟩
  · intro H l empty p hp s hs v u
    obtain ⟨_,_,_,t,x⟩ := v
    have d := (t.2.2 _ _ x).2.2.2.2.1 empty
    exact τ.single hw (fun _ m => sub _ (l _ m)) empty hs (op _ hp d _ hs u.2.2.1)
  intro K H i m n l h peel _ ih p _ s hs v u
  have ka : S.MemberSubset K A := fun _ z => sub _ (l _ z)
  have b := g₀.back_sub back ka
  obtain ⟨q,r,d,y,z⟩ := τ.growth_split hw f back v peel
  obtain ⟨t,x,e⟩ := g₀.fork peel.1 u.2.1
  obtain ⟨ht,hx⟩ := τ.fork_live peel.1 (g₀.first_le (g₀.peel_first peel) τ.cut b) e hs
  obtain ⟨qt,rx⟩ := g₀.save_down hw iv peel d e u
  exact τ.combine hw ka h b peel e (ih _ (τ.growth_tail y) _ ht y qt)
    (ih _ (τ.growth_tail z) _ hx z rx)

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
