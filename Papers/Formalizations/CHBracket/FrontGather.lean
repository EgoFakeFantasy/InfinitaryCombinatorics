import Formalizations.CHBracket.FrontBranches

/-!
# Combining repeated splits along a single cut

The cover is assembled by binary amalgamation until the next marked
coordinate is strictly later. The resulting certificate can be used with
a graph in which every edge strictly increases the cut index.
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

set_predicate Covered_d / frontCovered_m (B R T r) in S :=
  ⟪∀ q ∈ B, rd_entry0_sat_l(q,r,R) → ∃ v ∈ B, rd_entry0_sat_l(v,q,R) ∧
    ∃ t ∈ T, rd_entry0_sat_l(v,t,R)⟫

set_predicate Gather_d / frontGather_m (k w B R L E N U i s t T C) in S :=
  ⟪∀ p ∈ B, rd_entry0_sat_l(p,C,U) → restrict_sat_l(k,B,R,L,i,p,s) →
    ∃ r ∈ B, saveGrades_sat_l(k,w,B,R,L,E,N,C,p,r) ∧
      restrict_sat_l(k,B,R,L,i,r,t) ∧ Covered_d(B,R,T,r)⟫

abbrev Filtration.Covered (π : Filtration S) (T r) := Covered_d (S := S) π.B π.R T r

theorem Filtration.covered_join (π : Filtration S) (j : π.Join p q r)
    (x : π.Covered T p) (y : π.Covered T q) : π.Covered T r := by
  intro s hs sr
  obtain ⟨a,ha,e,d⟩ := j.1.2.2.2 _ hs sr
  obtain ⟨u,h,l,e'⟩ := d.elim (x _ ha) (y _ ha)
  exact ⟨u,h,π.trans h ha hs l e,e'⟩

namespace Grades
variable (g₀ : Grades π w)
abbrev Gather (U i s t T C) := Gather_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N U i s t T C

namespace Branches
variable {g₀ : Grades π w} (v₀ : g₀.Branches α a A U)
include v₀

theorem gather_step (comb : π.Combines) (h : g₀.Mask C)
    (d : g₀.Peel C D i m n) (ih : g₀.Gather U i s t T D) :
    g₀.Gather U i s t T C := by
  intro p _ e ps
  obtain ⟨q,r,b,j,l⟩ := v₀.children e d
  obtain ⟨hq,hr,_,_,pa,qa,ra⟩ := g₀.fork_spec d.1 b
  obtain rfl := π.unique pa ps
  obtain ⟨x,_,qx,xt,v⟩ := ih _ hq j qa
  obtain ⟨y,_,ry,yt,u⟩ := ih _ hr l ra
  obtain ⟨z,_,zt,pz,c⟩ := g₀.save_up v₀.hw comb h d b qx ry xt yt
  exact ⟨_,pz.2.1,pz,zt,π.covered_join c v u⟩

theorem gather (comb : π.Combines) (ik : S.mem i π.k) (u : g₀.Budget C) (back : g₀.BackOf i C)
    (later : ∀ p D j, Rd_entry_d p D U → π.Cut i p s → g₀.First D j → S.mem i j →
      ∃ r, π.Has r ∧ g₀.Save D p r ∧ π.Cut i r t ∧ π.Covered T r) :
    g₀.Gather U i s t T C := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let E := g₀.E
  let N := g₀.N
  refine g₀.mask_induction v₀.hw (P₀ := g₀.Gather U i s t T) u.1 u.2 ?_ ?_ ?_
  · intro X
    obtainₛ Y,y := ⟪D ∈ X | ¬ frontGather_sat_l(k,w,B,R,L,E,N,U,i,s,t,T,D)⟫
    exact ⟨Y,y⟩
  · intro D _ em p _ e ps
    exact later p D π.k e ps (.inl ⟨rfl,em⟩) ik
  intro D D' j m n sub h peel _ ih
  have v := g₀.peel_first peel
  rcases g₀.first_le v ik (g₀.back_sub back sub) with rfl|l
  · exact v₀.gather_step comb h peel ih
  exact fun _ _ e ps => later _ _ j e ps v l

end Branches
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
