import Formalizations.CHBracket.GradeSynchronize

/-!
# A finite predense decision with earlier splitting levels protected

Work first on one child, synchronize the other child to its prefix,
then work on the second child. Synchronize the first child once more.
The two finite predense lists still work on these stronger branches.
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

theorem refine_step (hw : S.IsOmega w) (comb : π.Combines)
    (h : g₀.Mask A) (peel : g₀.Peel A C i m n)
    (early : g₀.Earlier A T) (ih : g₀.Refinable T D C) : g₀.Refinable T D A := by
  intro p hp av
  have ei := peel.1
  have ik := g₀.below ei
  obtain ⟨z,v,a,_,_⟩ := peel.2.2.2.2.1
  have after := early _ ei _ peel.2.2.1 ⟨z,a,v⟩
  obtain ⟨q,r,f₀⟩ := g₀.fork ei hp
  obtain ⟨hq,hr,_,x,_,qx,rx⟩ := g₀.fork_spec ei f₀
  obtain ⟨pq,pr⟩ := g₀.later_fork ei after f₀
  obtain ⟨t,ht,d,d',j₀⟩ := ih q hq (g₀.available_below av pq)
  obtain ⟨y,ty⟩ := π.cut (.inr ik) ht
  obtain ⟨r',ry,e,e',_⟩ := g₀.sync peel after hr rx ty.1 (π.mono ht hq d.2.2.1 ty qx)
  obtain ⟨u,hu,l,l',j₁⟩ := ih r' e.2.1 (g₀.available_below av (g₀.save_trans pr e'))
  obtain ⟨b,ub⟩ := π.cut (.inr ik) hu
  obtain ⟨t',tb,o,o',_⟩ := g₀.sync peel after ht ty ub.1 (π.mono hu e.2.1 l.2.2.1 ub ry)
  obtain ⟨s,f₁,_,save,j⟩ := g₀.save_up hw comb h peel f₀
    (g₀.save_trans d o) (g₀.save_trans e l) tb ub
  exact ⟨s,f₁.1,save,g₀.later_up ei after f₀ f₁ save.2.2.1
      (g₀.save_trans d' o') (g₀.save_trans e' l'),
    π.cover_divide hw j.1 (π.cover_sub ht o.2.1 o.2.2.1 j₀) j₁⟩

theorem refinable (hw : S.IsOmega w) (comb : π.Combines)
    (h : g₀.Mask A) (fin : Finite_d (pairing π.z) w A) (early : g₀.Earlier A T) :
    g₀.Refinable T D A := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let E := g₀.E
  let N := g₀.N
  refine g₀.mask_induction hw h fin (P₀ := g₀.Refinable T D) ?_ ?_ ?_
  · intro X
    obtainₛ Y,l := ⟪U ∈ X | ¬ refinableRows_sat_l(k,w,B,R,L,E,N,T,D,U)⟫ using (pairing π.z)
    exact ⟨Y,l⟩
  · intro C _ e p hp av
    obtain ⟨q,f,d⟩ := av _ hp (g₀.save_refl T hp)
    refine ⟨q,d.2.1,⟨hp,d.2.1,d.2.2.1,?_⟩,d,π.cover_one hw f⟩
    rintro i _ n _ ⟨z,_,l⟩
    exact (e z l).elim
  intro X C i m n sub a peel _ ih
  refine g₀.refine_step hw comb a peel ?_ ih
  rintro i ei l hl ⟨z,b,t⟩
  exact early _ ei _ hl ⟨z,b,sub _ t⟩

theorem finite_decision (hw : S.IsOmega w) (comb : π.Combines)
    (h : g₀.Mask A) (fin : Finite_d (pairing π.z) w A)
    (hp : π.Has p) (dense : ∀ q, π.Has q → π.Le q p →
      ∃ r, S.mem r D ∧ π.Has r ∧ π.Le r q) :
    ∃ r, g₀.Save A p r ∧ π.FiniteCover w D r := by
  obtain ⟨O,emp⟩ := KP.exists_empty (ZF.modelsKP (ZFC.models_zf_l π.z))
  have v : g₀.Earlier A O := by
    rintro _ _ _ _ _ _ _ _ _ ⟨z,_,m⟩
    exact (emp z m).elim
  have a : g₀.Available O D p := by
    intro q hq l
    obtain ⟨r,m,hr,rq⟩ := dense q hq l.2.2.1
    refine ⟨r,m,hq,hr,rq,?_⟩
    rintro _ _ _ _ ⟨z,_,b⟩
    exact (emp z b).elim
  obtain ⟨r,_,e,_,f⟩ := g₀.refinable hw comb h fin v _ hp a
  exact ⟨r,e,f⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
