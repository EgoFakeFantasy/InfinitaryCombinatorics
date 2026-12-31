import Formalizations.CHBracket.GradePeel
import Formalizations.CHBracket.GradeOther

/-!
# Preservation on a finite family under a binary refinement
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

theorem save_prefix (ik : S.mem i π.k)
    (early : ∀ j, g₀.Active j → ∀ l, S.mem l w → Rd_entry_d j l A → ¬ S.mem j i)
    (hp : π.Has p) (la : π.Level i a) (e : π.Meet p a q) : g₀.Save A p q := by
  refine ⟨hp,e.1,e.2.1,?_⟩
  intro j ej l hl v
  have jk := g₀.below ej
  have le : i = j ∨ S.mem i j := by
    rcases π.ord.compare_eq_l π.z.1 ik jk with a|b|c
    · exact .inl a
    · exact .inr b
    exact (early _ ej _ hl v c).elim
  exact g₀.keep_prefix ej hl hp (π.level_mono (.inr jk) le la) e

theorem save_down (hw : S.IsOmega w) (iv : g₀.Intervals)
    (peel : g₀.Peel A C i m n) (d : g₀.Fork i p q r) (e : g₀.Fork i s t u)
    (k₀ : g₀.Save A p s) : g₀.Save C q t ∧ g₀.Save C r u := by
  obtain ⟨ei,hm,hn,v,del,_,bound⟩ := peel
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  have sc := (next_index π.z.1 (ow.mem hn)).mp v
  obtain ⟨z,a,w',_,_⟩ := id del
  obtain ⟨tq,ur,l₁,l₂⟩ := g₀.fork_down hw ei hm hn sc d e k₀.2.2.1
    (k₀.2.2.2 _ ei _ hn ⟨z,w',a⟩)
  have both : ∀ k, S.mem k g₀.E → ∀ l, S.mem l w → Rd_entry_d k l C →
      g₀.KeepsAt k l q t ∧ g₀.KeepsAt k l r u := by
    intro k ek l hl h
    by_cases eq : i = k
    · subst k
      have sub : S.MemberSubset l m := ((sc _).mp (bound _ hl h)).elim
        (ow.mem hm).transitive.memberSubset (fun e _ z => (e _).mp z)
      exact ⟨g₀.keep_le ei hm hl sub l₁,g₀.keep_le ei hm hl sub l₂⟩
    obtain ⟨b,g,v'⟩ := h
    exact g₀.other_down iv ei ek eq hl d e tq ur (k₀.2.2.2 _ ek _ hl ⟨b,g,del.sub _ v'⟩)
  obtain ⟨hq,hr,_⟩ := g₀.fork_spec ei d
  obtain ⟨ht,hu,_⟩ := g₀.fork_spec ei e
  exact ⟨⟨hq,ht,tq,fun _ k _ b x => (both _ k _ b x).1⟩,
    hr,hu,ur,fun _ k _ b x => (both _ k _ b x).2⟩

theorem save_up (hw : S.IsOmega w) (comb : π.Combines) (h : g₀.Mask A)
    (peel : g₀.Peel A C i m n) (d : g₀.Fork i p q r)
    (k₁ : g₀.Save C q t) (k₂ : g₀.Save C r u) (ta : π.Cut i t a) (ua : π.Cut i u a) :
    ∃ s, g₀.Fork i s t u ∧ π.Cut i s a ∧ g₀.Save A p s ∧ π.Join t u s := by
  obtain ⟨ei,hm,hn,v,del,_,bound⟩ := peel
  have kp' := ZF.modelsKP (ZFC.models_zf_l π.z)
  have ow := hw.isOrdinal kp'
  have sc := (next_index π.z.1 (ow.mem hn)).mp v
  obtain ⟨z,b,o,_,_⟩ := id del
  have pair : g₀.KeepsAt i m q t ∧ g₀.KeepsAt i m r u := by
    by_cases a₀ : ∃ x, S.mem x m
    · obtain ⟨x,hx⟩ := a₀
      have e := h.2 _ ei _ hn ⟨z,o,b⟩ _ sc.predecessor_mem _ hx
      have ne : m ≠ n := fun eq => KP.mem_irrefl_d kp' _ (show S.mem n n from eq ▸ sc.predecessor_mem)
      have l := del.retain e (fun _ => ne)
      exact ⟨k₁.2.2.2 _ ei _ hm l,k₂.2.2.2 _ ei _ hm l⟩
    have em : ∀ x, ¬ S.mem x m := fun _ u' => a₀ ⟨_,u'⟩
    exact ⟨g₀.keep_zero ei hm em k₁.1 k₁.2.1 k₁.2.2.1,
      g₀.keep_zero ei hm em k₂.1 k₂.2.1 k₂.2.2.1⟩
  obtain ⟨s,e,sa,sp,k₀,g⟩ := g₀.fork_up hw comb ei hm hn sc d k₁.2.1 k₂.2.1
    k₁.2.2.1 k₂.2.2.1 ta ua pair.1 pair.2
  refine ⟨s,e,sa,⟨d.1,e.1,sp,?_⟩,g⟩
  intro k ek l hl w'
  by_cases eq : i = k
  · subst k
    by_cases ln : l = n
    · exact ln.symm ▸ k₀
    exact g₀.keep_le ei hn hl ((ow.mem hn).transitive.memberSubset
      (bound _ hl (del.retain w' (fun _ => ln)))) k₀
  have y := del.retain w' (fun h => (eq h.symm).elim)
  exact g₀.other_up ei ek eq hl d e sp (k₁.2.2.2 _ ek _ hl y) (k₂.2.2.2 _ ek _ hl y)

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
