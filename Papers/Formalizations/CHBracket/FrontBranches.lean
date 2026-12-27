import Formalizations.CHBracket.FrontIndex

/-!
# Finite trees of restrictions

Nodes are pairs of a full condition and its remaining finite mask. All
nodes have a common cut at the initial segment. The graph can include
additional nodes as long as the same expansion rule applies to them.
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

namespace Grades
variable (g₀ : Grades π w)
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}

theorem peel_unique (hw : S.IsOmega w) (a : g₀.Peel A C i m n) (b : g₀.Peel A D j m' n') :
    i = j ∧ n = n' ∧ C = D := by
  obtain rfl := g₀.first_unique (g₀.peel_first a) (g₀.peel_first b)
  obtain ⟨_,_,hn,_,u,_,f⟩ := a
  obtain ⟨_,_,hn',_,v,_,t⟩ := b
  have eq : n = n' := by
    by_contra ne
    obtain ⟨z,m,k,_⟩ := id u
    obtain ⟨y,l,g,_⟩ := id v
    have nn := t _ hn (v.retain ⟨z,k,m⟩ (fun _ => ne))
    have nn' := f _ hn' (u.retain ⟨y,g,l⟩ (fun _ h => ne h.symm))
    have kp' := ZF.modelsKP (ZFC.models_zf_l π.z)
    exact KP.mem_irrefl_d kp' _ (((hw.isOrdinal kp').mem hn).transitive _ nn' _ nn)
  subst n'
  obtain ⟨z,_,k,s,h,l⟩ := u
  obtain ⟨y,_,g,d,e,a⟩ := v
  obtain rfl := kpair_unique_l _ π.z.1 k g
  refine ⟨rfl,rfl,π.z.1.eq_of_same_members _ _ fun x => ⟨fun m => ?_,fun m => ?_⟩⟩
  · exact (a _ (s _ m)).resolve_right (fun r => h (r ▸ m))
  exact (l _ (d _ m)).resolve_right (fun r => e (r ▸ m))

structure Branches (α a A U : S.Domain) : Prop where
  hw : S.IsOmega w
  cut : S.mem α π.k
  budget : g₀.Budget A
  tail : g₀.BackOf α A
  fin : Finite_d (pairing π.z) w U
  pairs : ∀ z, S.mem z U → ∃ p C, KPair_d S z p C
  nodes : ∀ p C, Rd_entry_d p C U →
    π.Has p ∧ π.Cut α p a ∧ S.MemberSubset C A ∧ g₀.Mask C
  split : ∀ p C, Rd_entry_d p C U → (∃ z, S.mem z C) →
    ∃ D i m n q r, g₀.Peel C D i m n ∧ g₀.Fork i p q r ∧
      Rd_entry_d q D U ∧ Rd_entry_d r D U

namespace Branches
variable {g₀ : Grades π w} (v₀ : g₀.Branches α a A U)
include v₀

theorem small (e : Rd_entry_d p C U) : g₀.Budget C :=
  ⟨(v₀.nodes _ _ e).2.2.2,ZF.finite_subset_l _ (ZFC.models_zf_l π.z) v₀.budget.2
    (v₀.nodes _ _ e).2.2.1⟩

theorem head (e : Rd_entry_d p C U) : ∃ i, g₀.First C i := g₀.first v₀.hw (v₀.small e)

theorem window (e : Rd_entry_d p C U) (d : g₀.First C i) :
    (α = i ∨ S.mem α i) ∧ π.Valid i :=
  ⟨g₀.first_le d v₀.cut (g₀.back_sub v₀.tail (v₀.nodes _ _ e).2.2.1),g₀.first_valid d⟩

theorem children (e : Rd_entry_d p C U) (d : g₀.Peel C D i m n) :
    ∃ q r, g₀.Fork i p q r ∧ Rd_entry_d q D U ∧ Rd_entry_d r D U := by
  obtain ⟨z,h,_⟩ := d.2.2.2.2.1.erase
  obtain ⟨_,_,_,_,q,r,peel,f,t⟩ := v₀.split _ _ e ⟨z,h⟩
  obtain ⟨rfl,_,rfl⟩ := g₀.peel_unique v₀.hw d peel
  exact ⟨q,r,f,t⟩

end Branches
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
