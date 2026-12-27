import Formalizations.CHBracket.FrontLabels

/-!
# The finite diagram after grouping the splits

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

namespace Grades
variable (g₀ : Grades π w)
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}

namespace Branches
variable {g₀ : Grades π w} (v₀ : g₀.Branches α a A U)
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Numbering
variable {v₀ : g₀.Branches α a A U} (e₀ : v₀.Numbering N V)


structure Diagram (e₀ : v₀.Numbering N V) (J E I D T : S.Domain) : Prop where
  indices : e₀.IndexTable J I
  cuts : Fn0_d N J I
  labels : e₀.NodeTable I D
  nodes : Fn0_d N π.B D
  edges : e₀.Edges I D E
  complete : e₀.Completions T

include e₀ in
theorem diagram (scope : ∀ i, (α = i ∨ S.mem α i) → π.Valid i → S.mem i J) :
    ∃ E I D T, e₀.Diagram J E I D T := by
  obtain ⟨I,t,f⟩ := e₀.indices scope
  obtain ⟨D,l,g⟩ := e₀.labels t f
  obtain ⟨E,r⟩ := e₀.edges I D
  obtain ⟨T,h⟩ := e₀.completions
  exact ⟨E,I,D,T,t,f,l,g,r,h⟩

namespace Diagram
variable {e₀ : v₀.Numbering N V} (d₀' : e₀.Diagram J E I₀ D T)
include d₀'

theorem cut_unique (m : Rd_entry_d x i I₀) (n : Rd_entry_d x j I₀) : i = j :=
  (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l π.z)) d₀'.cuts).1.2 _ _ _ m n

theorem node_unique (m : Rd_entry_d x p D) (n : Rd_entry_d x q D) : p = q :=
  (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l π.z)) d₀'.nodes).1.2 _ _ _ m n

theorem index (d : Decodes_d (S := S) U V x p C) (m : Rd_entry_d x i I₀) :
    g₀.First C i := by
  obtain ⟨_,_,_,_,u,v⟩ := (d₀'.indices.2 _ _).mp m
  obtain ⟨_,rfl⟩ := e₀.unique d u
  exact v

theorem label (d : Decodes_d (S := S) U V x p C) (m : Rd_entry_d x i I₀)
    (n : Rd_entry_d x s D) : π.Cut i p s := by
  obtain ⟨_,_,_,_,_,u,v,z⟩ := (d₀'.labels.2 _ _).mp n
  obtain ⟨rfl,_⟩ := e₀.unique d u
  obtain rfl := d₀'.cut_unique m v
  exact z

theorem save (d : Decodes_d (S := S) U V x p C) (m : Rd_entry_d x s T) :
    g₀.Save C p s := by
  obtain ⟨_,_,_,_,u,v⟩ := (d₀'.complete.2 _ _).mp m
  obtain ⟨rfl,rfl⟩ := e₀.unique d u
  exact v

theorem root (m : Rd_entry_d x s D) : π.Cut α s a := by
  obtain ⟨_,_,_,_,_,u,v,z⟩ := (d₀'.labels.2 _ _).mp m
  have h := member u
  obtain ⟨le,c⟩ := v₀.window h (d₀'.index u v)
  obtain ⟨hp,pa,_⟩ := v₀.nodes _ _ h
  obtain ⟨b,sb⟩ := π.cut (.inr v₀.cut) z.1.1
  exact π.unique (π.compose c le hp z sb) pa ▸ sb

theorem level (m : Rd_entry_d x i I₀) (n : Rd_entry_d x s D) : π.Level i s := by
  obtain ⟨_,_,u⟩ := e₀.at_node ((d₀'.indices.2 _ _).mp m).1
  exact (d₀'.label u m n).1

theorem strict (e : Rd_entry_d x y E) (m : Rd_entry_d x i I₀) (n : Rd_entry_d y j I₀) :
    S.mem i j := by
  obtain ⟨_,_,_,_,_,_,u,v,_,_,l,_⟩ := (d₀'.edges.2 _ _).mp e
  obtain rfl := d₀'.cut_unique m u
  obtain rfl := d₀'.cut_unique n v
  exact l

theorem cut (e : Rd_entry_d x y E) (m : Rd_entry_d x i I₀) (n : Rd_entry_d x s D)
    (t : Rd_entry_d y r D) : π.Cut i r s := by
  obtain ⟨_,_,_,_,_,_,u,_,v,l,_,z⟩ := (d₀'.edges.2 _ _).mp e
  obtain rfl := d₀'.cut_unique m u
  obtain rfl := d₀'.node_unique n v
  obtain rfl := d₀'.node_unique t l
  exact z

theorem leaf (m : Rd_entry_d x π.k I₀) (n : Rd_entry_d x s D) :
    ∃ C, Rd_entry_d s C U ∧ ∀ z, ¬ S.mem z C := by
  obtain ⟨p,C,u⟩ := e₀.at_node ((d₀'.indices.2 _ _).mp m).1
  have h := member u
  have ps := d₀'.label u m n
  obtain rfl := π.unique ps (π.self (π.total (v₀.nodes _ _ h).1))
  exact ⟨C,h,g₀.first_empty (d₀'.index u m)⟩

end Diagram
end Numbering
end Branches
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
