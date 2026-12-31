import Formalizations.CHBracket.GradeRootDense
import Formalizations.CHBracket.GradeSynchronize

/-!
# Amalgamating choices made over the root

A local choice can be required to preserve a fixed set of tail grades.
Across all the branches we also preserve a finite set of root grades.
On the output, changing just the root suffices to recover a local choice.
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

abbrev FrontOf (α A : S.Domain) :=
  ∀ i, g₀.Active i → ∀ n, S.mem n w → Rd_entry_d i n A → S.mem i α
abbrev BackOf (α T : S.Domain) :=
  ∀ i, g₀.Active i → ∀ n, S.mem n w → Rd_entry_d i n T → α = i ∨ S.mem α i
abbrev RootChoice (α T D p) := RootChoice_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α T D p
abbrev Patchable (α T D A) := Patchable_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α T D A

theorem rebase_save (h : g₀.BackOf α T) (d : π.Rebase α p q) : g₀.Save T p q :=
  ⟨d.1,(π.rebase_le d).1,(π.rebase_le d).2,fun _ e _ v t =>
    g₀.rebase_keep e v (h _ e _ v t) d⟩

theorem root_below (h : g₀.RootChoice α T D p) (e : π.Rebase α p q) :
    g₀.RootChoice α T D q :=
  fun _ m d => h _ m (π.rebase_trans e d)

theorem patch_step (hw : S.IsOmega w) (comb : π.Combines) (ak : S.mem α π.k)
    (h : g₀.Mask A) (peel : g₀.Peel A C i m n)
    (front : g₀.FrontOf α A) (back : g₀.BackOf α T)
    (ih : g₀.Patchable α T D C) : g₀.Patchable α T D A := by
  intro p hp av
  have ei := peel.1
  have ik := g₀.below ei
  obtain ⟨z,v,a,_,_⟩ := peel.2.2.2.2.1
  have ia := front _ ei _ peel.2.2.1 ⟨z,a,v⟩
  have after : ∀ k, g₀.Active k → ∀ l, S.mem l w → Rd_entry_d k l T → S.mem i k := by
    intro k ek l hl u
    rcases back _ ek _ hl u with rfl|e
    · exact ia
    exact (π.ord.mem (g₀.below ek)).transitive _ e _ ia
  obtain ⟨q,r,f₀⟩ := g₀.fork ei hp
  obtain ⟨hq,hr,_,x,_,qx,rx⟩ := g₀.fork_spec ei f₀
  obtain ⟨pq,pr⟩ := g₀.rebase_fork ei ak ia f₀
  obtain ⟨t,ht,d,d',j₀⟩ := ih q hq (g₀.root_below av pq)
  obtain ⟨y,ty⟩ := π.cut (.inr ik) ht
  obtain ⟨r',ry,e,e',rr₀⟩ := g₀.sync peel after hr rx ty.1 (π.mono ht hq d.2.2.1 ty qx)
  have rr' := π.rebase_of_meet (.inr ak) hr (π.level_mono (.inr ak) (.inr ia) ty.1) rr₀
  obtain ⟨u,hu,l,l',j₁⟩ := ih r' e.2.1 (g₀.root_below av (π.rebase_trans pr rr'))
  obtain ⟨b,ub⟩ := π.cut (.inr ik) hu
  obtain ⟨t',tb,o,o',tt'⟩ := g₀.sync peel after ht ty ub.1 (π.mono hu e.2.1 l.2.2.1 ub ry)
  obtain ⟨s,f₁,_,save,j⟩ := g₀.save_up hw comb h peel f₀
    (g₀.save_trans d o) (g₀.save_trans e l) tb ub
  obtain ⟨st,su⟩ := g₀.rebase_fork ei ak ia f₁
  exact ⟨s,f₁.1,save,g₀.later_up ei after f₀ f₁ save.2.2.1
      (g₀.save_trans d' o') (g₀.save_trans e' l'),
    π.dense_join ak f₁.1 st su j.1 (π.dense_rebase j₀
      (π.rebase_of_meet (.inr ak) ht (π.level_mono (.inr ak) (.inr ia) ub.1) tt')) j₁⟩

theorem patchable (hw : S.IsOmega w) (comb : π.Combines) (ak : S.mem α π.k)
    (op : π.RootOpen α D) (h : g₀.Mask A) (fin : Finite_d (pairing π.z) w A)
    (front : g₀.FrontOf α A) (back : g₀.BackOf α T) : g₀.Patchable α T D A := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let E := g₀.E
  let N := g₀.N
  refine g₀.mask_induction hw h fin (P₀ := g₀.Patchable α T D) ?_ ?_ ?_
  · intro X
    obtainₛ Y,l := ⟪U ∈ X | ¬ patchableRows_sat_l(k,w,B,R,L,E,N,α,T,D,U)⟫
    exact ⟨Y,l⟩
  · intro C _ e p hp av
    obtain ⟨q,f,d⟩ := av _ hp (π.rebase_refl (.inr ak) hp)
    refine ⟨q,d.2.1,⟨hp,d.2.1,d.2.2.1,?_⟩,d,fun r hr v =>
      ⟨r,op _ f _ v,π.rebase_refl (.inr ak) hr⟩⟩
    rintro i _ n _ ⟨z,_,l⟩
    exact (e z l).elim
  intro X C i m n sub a peel _ ih
  refine g₀.patch_step hw comb ak a peel ?_ back ih
  rintro i ei l hl ⟨z,b,t⟩
  exact front _ ei _ hl ⟨z,b,sub _ t⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
