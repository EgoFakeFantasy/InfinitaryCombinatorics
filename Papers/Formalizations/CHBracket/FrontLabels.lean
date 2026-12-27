import Formalizations.CHBracket.FrontNumbers

/-!
# Labeling a finite expansion by cut indices and initial segments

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


abbrev IndexTable (_e : v₀.Numbering N V) (J I : S.Domain) :=
  Table N J I (fun x i => ∃ p C, Decodes_d (S := S) U V x p C ∧ g₀.First C i)
abbrev NodeTable (_e : v₀.Numbering N V) (I D : S.Domain) :=
  Table N π.B D (fun x s => ∃ p C i, Decodes_d (S := S) U V x p C ∧
    Rd_entry_d x i I ∧ π.Cut i p s)
abbrev Completions (_e : v₀.Numbering N V) (T : S.Domain) :=
  Table N π.B T (fun x s => ∃ p C, Decodes_d (S := S) U V x p C ∧ g₀.Save C p s)
abbrev Edges (_e : v₀.Numbering N V) (I D E : S.Domain) :=
  Table N N E (fun x y => ∃ i j p q, Rd_entry_d x i I ∧ Rd_entry_d y j I ∧
    Rd_entry_d x p D ∧ Rd_entry_d y q D ∧ S.mem i j ∧ π.Cut i q p)

include e₀

theorem indices (scope : ∀ i, (α = i ∨ S.mem α i) → π.Valid i → S.mem i J) :
    ∃ I, e₀.IndexTable J I ∧ Fn0_d N J I := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let k := π.k
  let E := g₀.E
  obtain ⟨X,l⟩ := KP.kprod_exists_l kp' N J
  obtainₛ I,u := ⟪z ∈ X | ∃ x i, kpair0_sat_l(z,x,i) ∧
    ∃ p C, frontDecodes_sat_l(U,V,x,p,C) ∧ frontIndex_sat_l(k,w,E,C,i)⟫
  have t : e₀.IndexTable J I := cut_table kp' l u
  refine ⟨I,t,t.graph ?_ ?_⟩
  · intro x m
    obtain ⟨p,C,d⟩ := e₀.at_node m
    obtain ⟨i,h⟩ := v₀.head (member d)
    have v := v₀.window (member d) h
    exact ⟨i,scope i v.1 v.2,p,C,d,h⟩
  rintro _ _ _ _ _ _ ⟨_,_,x,d⟩ ⟨_,_,y,h⟩
  obtain ⟨_,rfl⟩ := e₀.unique x y
  exact g₀.first_unique d h

theorem labels (t : e₀.IndexTable J I) (f : Fn0_d N J I) :
    ∃ D, e₀.NodeTable I D ∧ Fn0_d N π.B D := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,l⟩ := KP.kprod_exists_l kp' N B
  obtainₛ D,u := ⟪z ∈ X | ∃ x s, kpair0_sat_l(z,x,s) ∧ ∃ p C i, frontDecodes_sat_l(U,V,x,p,C) ∧
    rd_entry0_sat_l(x,i,I) ∧ restrict_sat_l(k,B,R,L,i,p,s)⟫
  have d : e₀.NodeTable I D := cut_table kp' l u
  refine ⟨D,d,d.graph ?_ ?_⟩
  · intro x m
    obtain ⟨i,_,a'⟩ := f.2.1 _ m
    obtain ⟨_,_,p,C,o,v⟩ := (t.2 _ _).mp a'
    obtain ⟨s,ps⟩ := π.cut (g₀.first_valid v) (v₀.nodes _ _ (member o)).1
    exact ⟨s,ps.1.1,p,C,i,o,a',ps⟩
  rintro _ _ _ _ _ _ ⟨_,_,_,x,a',z⟩ ⟨_,_,_,y,b',l'⟩
  obtain ⟨rfl,_⟩ := e₀.unique x y
  obtain rfl := (fn0_function_l kp' f).1.2 _ _ _ a' b'
  exact π.unique z l'

theorem completions : ∃ T, e₀.Completions T := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  have kp' := ZF.modelsKP zf'
  let E := g₀.E
  let Y := g₀.N
  obtain ⟨X,l⟩ := KP.kprod_exists_l kp' N B
  obtainₛ T,u := ⟪z ∈ X | ∃ x s, kpair0_sat_l(z,x,s) ∧ ∃ p C, frontDecodes_sat_l(U,V,x,p,C) ∧
    saveGrades_sat_l(k,w,B,R,L,E,Y,C,p,s)⟫
  exact ⟨T,cut_table kp' l u⟩

theorem edges (I D : S.Domain) : ∃ E, e₀.Edges I D E := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,l⟩ := KP.kprod_exists_l kp' N N
  obtainₛ E,u := ⟪z ∈ X | ∃ x y, kpair0_sat_l(z,x,y) ∧ ∃ i j p q,
    rd_entry0_sat_l(x,i,I) ∧ rd_entry0_sat_l(y,j,I) ∧ rd_entry0_sat_l(x,p,D) ∧
    rd_entry0_sat_l(y,q,D) ∧ i ∈ j ∧ restrict_sat_l(k,B,R,L,i,q,p)⟫
  exact ⟨E,cut_table kp' l u⟩

end Numbering
end Branches
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
