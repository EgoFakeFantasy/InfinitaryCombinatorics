import Formalizations.CHBracket.FrontDown

/-!
# Decisions on every member of a protected front in the quotient

The dense set may be new. The two sides are synchronized at the cut of
their split, and persistence keeps earlier decisions in force.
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

set_predicate Dense_d / frontDense_m (Q R D p) in S :=
  ⟪∀ q ∈ Q, rd_entry0_sat_l(q,p,R) → ∃ s ∈ Q, rd_entry0_sat_l(s,q,R) ∧ s ∈ D⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Decidable_d / frontDecidable_m (k w B R L E M N α G Q A D C) in S using I :=
  ⟪∀ p ∈ Q, Dense_d(Q,R,D,p) → ∃ s ∈ Q, saveGrades_sat_l(k,w,B,R,L,E,N,C,p,s) ∧
    frontGrowth_sat_l(k,w,B,R,L,E,M,α,G,A,D,C,s)⟫

abbrev Dense (D p) := Dense_d (S := S) τ.Q π.R D p
abbrev DecidableOn (g₀ : Grades π w) (A D C) :=
  Decidable_d (pairing π.z) π.k w π.B π.R π.L g₀.E g₀.M g₀.N τ.α τ.G τ.Q A D C

theorem dense_below (d : τ.Dense D p) (hp : S.mem p τ.Q) (hq : S.mem q τ.Q)
    (qp : π.Le q p) : τ.Dense D q :=
  fun _ hr rq => d _ hr (π.trans (τ.has hr) (τ.has hq) (τ.has hp) rq qp)

theorem decision_step (hw : S.IsOmega w) (comb : π.Combines)
    (sub : S.MemberSubset C A) (mask : g₀.Mask C) (back : g₀.BackOf τ.α C)
    (peel : g₀.Peel C H i m n) (ih : τ.DecidableOn g₀ A D H)
    (stay : τ.Persistent g₀ A D H) : τ.DecidableOn g₀ A D C := by
  intro p hp d
  have ei := peel.1
  have ik := g₀.below ei
  have ai := g₀.first_le (g₀.peel_first peel) τ.cut back
  obtain ⟨q,r,f⟩ := g₀.fork ei (τ.has hp)
  obtain ⟨hq,hr⟩ := τ.fork_live ei ai f hp
  obtain ⟨_,hr',div,a,_,qa,ra⟩ := g₀.fork_spec ei f
  obtain ⟨t,ht,u,t'⟩ := ih _ hq (τ.dense_below d hp hq div.1)
  obtain ⟨x,tx⟩ := π.cut (.inr ik) u.2.1
  obtain ⟨s,hs,sx,l,_⟩ := τ.align peel back hr' ra ht tx (π.mono u.2.1 u.1 u.2.2.1 tx qa)
  have ds := τ.dense_below (τ.dense_below d hp hr div.2.1) hr hs l.2.2.1
  obtain ⟨z,hz,v,z'⟩ := ih _ hs ds
  obtain ⟨b,zb⟩ := π.cut (.inr ik) v.2.1
  obtain ⟨y,hy,yb,o,_⟩ := τ.align peel back u.2.1 tx hz zb (π.mono v.2.1 v.1 v.2.2.1 zb sx)
  obtain ⟨r',f',_,k',_⟩ := g₀.save_up hw comb mask peel f
    (g₀.save_trans u o) (g₀.save_trans l v) yb zb
  exact ⟨r',τ.fork_parent ei ai f' hy,k',
    τ.combine hw sub mask back peel f' (stay _ ht _ hy t' o) z'⟩

theorem decide_on (hw : S.IsOmega w) (comb : π.Combines) (iv : g₀.Intervals)
    (b : g₀.Budget A) (back : g₀.BackOf τ.α A) (op : τ.Down D) :
    τ.DecidableOn g₀ A D A := by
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
  refine g₀.mask_induction hw (P₀ := τ.DecidableOn g₀ A D) b.1 b.2 ?_ ?_ ?_
  · intro X
    obtainₛ Y,y := ⟪H ∈ X | ¬ frontDecidable_sat_l(k,w,B,R,L,E,M,N,α,G,Q,A,D,H)⟫
      using (pairing π.z)
    exact ⟨Y,y⟩
  · intro C sub emp p hp d
    obtain ⟨r,h,l,u⟩ := d _ hp (π.refl (τ.has hp))
    exact ⟨r,h,⟨τ.has hp,τ.has h,l,fun _ _ _ _ ⟨_,_,e⟩ => (emp _ e).elim⟩,
      τ.single hw sub emp h u⟩
  intro C H i m n sub mask peel f ih
  exact τ.decision_step hw comb sub mask (g₀.back_sub back sub) peel ih
    (τ.persist hw iv b back op (fun _ l => sub _ (peel.2.2.2.2.1.sub _ l)) f)

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
