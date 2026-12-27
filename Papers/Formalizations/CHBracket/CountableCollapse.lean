import Formalizations.CHBracket.CountableClubs
import Formalizations.CHBracket.SentenceModels

/-!
# Collapse on a countable family of representatives

The ambient structure can be ill-founded. Only membership as restricted
to the family is required to be well-founded. Representatives may repeat.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey
abbrev 𝕍 := ZFSet.{0}

variable {M : Structure.{1}} {n : ℕ}

def assign {T : Type 1} (f : T → M.Domain) (b : Fin n → T) (c : T) : Env M n :=
  ⟨fun i => f (b i),fun _ => f c⟩

theorem assign_push {T : Type 1} (f : T → M.Domain) (b : Fin n → T) (c x : T) :
    assign f (Fin.cons x b) c = (assign f b c).push (f x) := by
  apply congrArg₂ (@Env.mk M _) _ rfl
  funext i
  cases i using Fin.cases <;> rfl

structure Fragment (M : Structure.{1}) where
  T : Type 1
  size : Countable T
  inh : Nonempty T
  rep : T → M.Domain
  ext : Extensional M
  diff : ∀ x y, (∃ z, M.mem z (rep x) ∧ ¬ M.mem z (rep y)) →
    ∃ t, M.mem (rep t) (rep x) ∧ ¬ M.mem (rep t) (rep y)
  fill : ∀ {n} (φ : Formula 1 (n+1)) (b : Fin n → T) (c : T),
    (∃ z, Formula.satisfies ((assign rep b c).push z) φ) →
      ∃ t, Formula.satisfies ((assign rep b c).push (rep t)) φ
  wf : WellFounded (fun x y => M.mem (rep x) (rep y))

structure TransitiveModel where
  V : 𝕍
  small : Countable ↥V
  inh : Nonempty ↥V
  trans : V.IsTransitive

abbrev TransitiveModel.model (N : TransitiveModel) := structureOn N.V N.inh

theorem TransitiveModel.ext (N : TransitiveModel) : Extensional N.model := by
  constructor
  intro x y h
  apply Subtype.ext
  exact ZFSet.ext fun _ => ⟨fun k => (h ⟨_,N.trans _ x.property k⟩).mp k,
    fun k => (h ⟨_,N.trans _ y.property k⟩).mpr k⟩

namespace Fragment
attribute [instance] size
variable (F : Fragment M)

abbrev pred (x y : F.T) := M.mem (F.rep x) (F.rep y)

def contents (a : F.T) (f : ∀ x, F.pred x a → 𝕍) : 𝕍 :=
  ZFSet.range (fun x : {x // F.pred x a} => f x.val x.property)

def col : F.T → 𝕍 := F.wf.fix (C := fun _ => 𝕍) F.contents

theorem child (a : F.T) (x : 𝕍) :
    x ∈ F.col a ↔ ∃ b, F.pred b a ∧ F.col b = x := by
  have e : F.col a = F.contents a (fun b _ => F.col b) :=
    F.wf.fix_eq (C := fun _ => 𝕍) F.contents a
  rw [e,contents,ZFSet.mem_range]
  exact ⟨fun ⟨b,h⟩ => ⟨_,b.property,h⟩,fun ⟨b,h,t⟩ => ⟨⟨b,h⟩,t⟩⟩

theorem below {a b : F.T} (h : F.pred a b) : F.col a ∈ F.col b :=
  (F.child _ _).mpr ⟨_,h,rfl⟩

theorem same {a b : F.T} (h : F.rep a = F.rep b) : F.col a = F.col b := by
  apply ZFSet.ext
  intro x
  rw [F.child,F.child]
  unfold pred
  rw [h]

theorem unique (z : 𝕍) : ∀ a b, F.col a = z → F.col b = z → F.rep a = F.rep b := by
  induction z using ZFSet.mem_wf.induction with
  | h z ih =>
    intro a b u v
    have step (x y : F.T) (hx : F.col x = z) (hy : F.col y = z)
        (d : M.Domain) (p : M.mem d (F.rep x)) : M.mem d (F.rep y) := by
      by_contra bad
      obtain ⟨t,i,j⟩ := F.diff x y ⟨_,p,bad⟩
      have m : F.col t ∈ z := hx ▸ F.below i
      obtain ⟨s,q,e⟩ := (F.child y _).mp (hy.symm ▸ m)
      exact j ((ih _ m s t e rfl) ▸ (show M.mem (F.rep s) (F.rep y) from q))
    exact F.ext.eq_of_same_members _ _ fun d => ⟨step a b u v d,step b a v u d⟩

theorem eq (a b : F.T) : F.col a = F.col b ↔ F.rep a = F.rep b :=
  ⟨fun e => F.unique _ a b e rfl,F.same⟩

theorem mem (a b : F.T) : F.col a ∈ F.col b ↔ F.pred a b := by
  refine ⟨fun h => ?_,F.below⟩
  obtain ⟨x,p,u⟩ := (F.child _ _).mp h
  unfold pred at *
  exact (F.eq _ _).mp u ▸ p

def V : 𝕍 := ZFSet.range F.col

def val (x : F.T) : ↥F.V := ⟨F.col x,ZFSet.mem_range.mpr ⟨x,rfl⟩⟩

theorem onto : Function.Surjective F.val := by
  intro x
  obtain ⟨t,e⟩ := ZFSet.mem_range.mp x.property
  exact ⟨t,Subtype.ext e⟩

def result : TransitiveModel where
  V := F.V
  small := F.onto.countable
  inh := F.inh.map F.val
  trans := by
    intro x hx y hy
    obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨b,_,rfl⟩ := (F.child a _).mp hy
    exact (F.val b).property

end Fragment
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end
