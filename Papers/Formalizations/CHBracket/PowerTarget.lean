import Formalizations.CHBracket.PowerCollapse

/-!
# The transitive target and the atomic cases of Łoś

An element of the target has an internal representative. The three
atomic tests use the previously established internal decisions.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace Source
variable (S : Source κ)

def image := ZFSet.range S.collapse

theorem elems {x : Z} : x ∈ S.image ↔ ∃ a, S.collapse a = x := ZFSet.mem_range

theorem hit (a : S.T) : S.collapse a ∈ S.image := S.elems.mpr ⟨a,rfl⟩

def out (a : S.T) : ↥S.image := ⟨S.collapse a,S.hit a⟩

theorem onto : Function.Surjective S.out := by
  intro x
  obtain ⟨a,e⟩ := S.elems.mp x.property
  exact ⟨a,Subtype.ext e⟩

theorem transitive : S.image.IsTransitive := by
  intro x hx y hy
  obtain ⟨a,rfl⟩ := S.elems.mp hx
  obtain ⟨b,_,t⟩ := (S.predecessor _ _).mp hy
  exact S.elems.mpr ⟨b,t⟩

def model := structureOn S.image ⟨S.out S.diag⟩

theorem extensional : Extensional S.model := by
  constructor
  intro x y h
  exact Subtype.ext (ZFSet.ext fun z =>
    ⟨fun u => (h ⟨z,S.transitive.subset_of_mem x.property u⟩).mp u,
     fun u => (h ⟨z,S.transitive.subset_of_mem y.property u⟩).mpr u⟩)

theorem holds {P : Prop} {Q : Stage κ → Prop} (a : P ↔ ∀ᶠ i in S.U, Q i)
    (d : (∀ᶠ i in S.U, Q i) ∨ ∀ᶠ i in S.U, ¬ Q i) : ∀ᶠ i in S.U, P ↔ Q i := by
  rcases d with h|h
  · exact h.mono fun _ e => iff_of_true (a.mpr h) e
  have p : ¬ P := fun z => by
    obtain ⟨_,q,nq⟩ := ((a.mp z).and h).exists
    exact nq q
  exact h.mono fun _ e => iff_of_false p e

theorem mem (a b : S.T) :
    ∀ᶠ i in S.U, S.model.mem (S.out a) (S.out b) ↔ (a.f i).val ∈ (b.f i).val :=
  S.holds (S.collapse_mem a b) (S.membership a b)

theorem subset (a b : S.T) :
    (∀ z, S.model.mem z (S.out a) → S.model.mem z (S.out b)) ↔
      ∀ᶠ i in S.U, (a.f i).val ⊆ (b.f i).val := by
  constructor
  · intro h
    rcases S.splitting a b with e|e
    · exact e
    obtain ⟨z,u,v⟩ := S.separates e
    exact (v ((S.collapse_mem z b).mp (h (S.out z) (S.below_image u)))).elim
  intro h x hx
  obtain ⟨z,rfl⟩ := S.onto x
  have t := (S.collapse_mem z a).mp hx
  exact S.below_image ((h.and t).mono fun _ p => p.1 p.2)

theorem incl (a b : S.T) : ∀ᶠ i in S.U,
    (∀ z, S.model.mem z (S.out a) → S.model.mem z (S.out b)) ↔
      ∀ z : Val S.W, z.val ∈ (a.f i).val → z.val ∈ (b.f i).val := by
  refine (S.holds (S.subset a b) (S.splitting a b)).mono fun i hi => hi.trans ?_
  exact ⟨fun h _ e => h e,fun h _ e => h ⟨_,World.down (a.f i).property e⟩ e⟩

theorem same (a b : S.T) : ∀ᶠ i in S.U,
    (∀ z, S.model.mem z (S.out a) ↔ S.model.mem z (S.out b)) ↔
      ∀ z : Val S.W, z.val ∈ (a.f i).val ↔ z.val ∈ (b.f i).val := by
  refine ((S.incl a b).and (S.incl b a)).mono fun i ⟨h,k⟩ => ?_
  exact ⟨fun s z => ⟨h.mp (fun t => (s t).mp) z,k.mp (fun t => (s t).mpr) z⟩,
    fun s z => ⟨h.mpr (fun t => (s t).mp) z,k.mpr (fun t => (s t).mpr) z⟩⟩

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
