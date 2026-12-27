import Formalizations.CHBracket.SelectionHeadPairs

/-!
# Selecting a first-coordinate child

Forget the new bit to find the old first address, then use the
bit to choose the corresponding member of the ordered pair.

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

set_predicate HeadPick_d / selectionHeadPick_m (n F R y u) in S :=
  ⟪∃ x t z p q, historyTrunc_sat_l(n,y,x) ∧ rd_entry0_sat_l(x,t,F) ∧
    rd_entry0_sat_l(t,z,R) ∧ kpair0_sat_l(z,p,q) ∧
    (¬ n ∈ y → Formula.satisfies_extensionalEq_iff_eq(u,p)) ∧
    (n ∈ y → Formula.satisfies_extensionalEq_iff_eq(u,q))⟫

namespace HeadChoices
variable (c₁ : HeadChoices (S := S) N K α l C a b F G R)
include c₁

theorem pick (Z : S.Models ZFC) (f : Fn0_d X N F)
    (j : Trunc_d (S := S) n y x) (e : Rd_entry_d x t F) (g : Rd_entry_d t z R)
    (h : KPair_d S z p q) (d : HeadPick_d (S := S) n F R y u) :
    (¬ S.mem n y → u = p) ∧ (S.mem n y → u = q) := by
  obtain ⟨_,_,_,_,_,j',e',g',h',m⟩ := d
  obtain rfl := prefix_unique Z j j'
  obtain rfl := fixed Z f e e'
  obtain rfl := c₁.unique g g'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ h h'
  exact m

theorem close (Z : S.Models ZFC) (f : Fn0_d X N F)
    (j : Trunc_d (S := S) n y x) (e : Rd_entry_d x t F)
    (d : HeadPick_d (S := S) n F R y u) : Near_d (S := S) l t u := by
  obtain ⟨z,p,q,g,h,_,_,m,r,_⟩ := c₁.get e
  have w' := c₁.pick Z f j e g h d
  by_cases b' : S.mem n y
  · rwa [w'.2 b']
  rwa [w'.1 b']

theorem same (Z : S.Models ZFC) (f : Fn0_d X N F)
    (j : Trunc_d (S := S) n y x) (e : Rd_entry_d x t F)
    (j' : Trunc_d (S := S) n y' x') (e' : Rd_entry_d x' t F)
    (d : HeadPick_d (S := S) n F R y u) (d' : HeadPick_d (S := S) n F R y' v)
    (h : S.mem n y ↔ S.mem n y') : u = v := by
  obtain ⟨z,p,q,g,w',_⟩ := c₁.get e
  have left := c₁.pick Z f j e g w' d
  have right := c₁.pick Z f j' e' g w' d'
  by_cases b' : S.mem n y
  · exact (left.2 b').trans (right.2 (h.mp b')).symm
  exact (left.1 b').trans (right.1 (mt h.mpr b')).symm

theorem opposite (Z : S.Models ZFC) (f : Fn0_d X N F)
    (j : Trunc_d (S := S) n y x) (e : Rd_entry_d x t F)
    (j' : Trunc_d (S := S) n y' x') (e' : Rd_entry_d x' t F)
    (d : HeadPick_d (S := S) n F R y u) (d' : HeadPick_d (S := S) n F R y' v)
    (hy : ¬ S.mem n y) (hy' : S.mem n y') :
    Before_d (S := S) K α u v ∧ ∀ h r, Rd_entry_d h r G → Both_d (S := S) C u v r a b := by
  obtain ⟨z,p,q,g,w',_,_,_,_,m⟩ := c₁.get e
  rwa [(c₁.pick Z f j e g w' d).1 hy,(c₁.pick Z f j' e' g w' d').2 hy']

theorem assemble (Z : S.Models ZFC) (pow : S.IsPowerSetOf X n)
    (f : Fn0_d X N F) (Y : S.Domain) :
    ∃ J, Fn0_d Y N J ∧ ∀ t u, Rd_entry_d t u J → HeadPick_d (S := S) n F R t u := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' Y N
  obtainₛ J,h := ⟪z ∈ V | ∃ t u, kpair0_sat_l(z,t,u) ∧ selectionHeadPick_sat_l(n,F,R,t,u)⟫
  have q : Table Y N J (HeadPick_d (S := S) n F R) := cut_table kp' v h
  refine ⟨J,q.graph ?_ ?_,fun _ _ e => ((q.2 _ _).mp e).2.2⟩
  · intro t _
    obtain ⟨x,j⟩ := truncate Z n t
    obtain ⟨u,_,e⟩ := f.2.1 _ ((pow _).mpr (trunc_sub j))
    obtain ⟨z,p,r,g,k',m,l',_⟩ := c₁.get e
    by_cases ht : S.mem n t
    · exact ⟨r,l',x,u,z,p,r,j,e,g,k',fun b => (b ht).elim,fun _ => rfl⟩
    exact ⟨p,m,x,u,z,p,r,j,e,g,k',fun _ => rfl,fun b => (ht b).elim⟩
  intro t _ u _ r _ d d'
  obtain ⟨x,j⟩ := truncate Z n t
  obtain ⟨s,_,e⟩ := f.2.1 _ ((pow _).mpr (trunc_sub j))
  exact c₁.same Z f j e j e d d' Iff.rfl

end HeadChoices

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
