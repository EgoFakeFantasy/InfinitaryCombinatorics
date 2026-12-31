import Formalizations.CHBracket.ElementarySource
import Formalizations.CHBracket.SkolemClosure

/-!
# Producing an elementary submodel from Skolem closure

All chosen witnesses are elements of the host. Passing from a
family of these elements to its underlying set preserves the
external cardinal bound.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Reflection
variable {V : World}

def pickVal (V : World) (P : ↥V.U → Prop) : ↥V.U :=
  if e : ∃ x, P x then e.choose else V.inhabited.some

theorem pickVal_spec {P : ↥V.U → Prop} (h : ∃ x, P x) : P (pickVal V P) := by
  rw [pickVal,dite_eq_left h]
  exact h.choose_spec

def witnessOps (V : World) : Ops ↥V.U where
  d a b := pickVal V (fun z => z.val ∈ a.val ∧ z.val ∉ b.val)
  p φ b f := pickVal V (fun z => Formula.satisfies ((⟨b,f⟩ : Env V.M _).push z) φ)

def realize (V : World) (s : Set ↥V.U) : Z :=
  ZFSet.sep (fun z => ∃ x ∈ s, x.val = z) V.U

theorem realize_iff {s : Set ↥V.U} {x} :
    x ∈ realize V s ↔ ∃ y ∈ s, y.val = x := by
  rw [realize,ZFSet.mem_sep]
  exact ⟨And.right,fun p => ⟨by obtain ⟨y,_,rfl⟩ := p; exact y.property,p⟩⟩

theorem at_val {s : Set ↥V.U} {x : ↥V.U} : x.val ∈ realize V s ↔ x ∈ s :=
  realize_iff.trans ⟨fun ⟨y,t,u⟩ => (show y = x from Subtype.ext u) ▸ t,fun t => ⟨_,t,rfl⟩⟩

theorem realize_size {s : Set ↥V.U} (h : Fits κ s) : (realize V s).card ≤ κ := by
  let g : s → ↥(realize V s) := fun y => ⟨_,at_val.mpr y.property⟩
  have t : Function.Surjective g := by
    intro x
    obtain ⟨y,p,e⟩ := realize_iff.mp x.property
    exact ⟨⟨y,p⟩,Subtype.ext e⟩
  exact fits_iff.mp ((mk_le_of_surjective t).trans h)

def fromClosure {s : Set ↥V.U} (p : s.Nonempty) (h : (witnessOps V).Closed s) :
    Candidate V where
  X := realize V s
  inh := ⟨⟨_,at_val.mpr p.choose_spec⟩⟩
  sub := fun _ a => (ZFSet.mem_sep.mp a).1
  diff := by
    intro a u b v t
    obtain ⟨x,hx,rfl⟩ := realize_iff.mp u
    obtain ⟨y,hy,rfl⟩ := realize_iff.mp v
    have e : ∃ z : V.M.Domain, z.val ∈ x.val ∧ z.val ∉ y.val := by
      by_contra bad
      exact t (fun _ l => Classical.byContradiction fun n =>
        bad ⟨⟨_,World.down x.property l⟩,l,n⟩)
    exact ⟨_,at_val.mpr (h.sep _ hx _ hy),pickVal_spec e⟩
  fill := by
    intro n φ η a b e
    exact ⟨_,at_val.mpr (h.all φ η.bound η.free (fun i => at_val.mp (a i))
      (fun i => at_val.mp (b i))),pickVal_spec e⟩

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
