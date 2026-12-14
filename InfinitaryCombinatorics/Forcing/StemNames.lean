import InfinitaryCombinatorics.Forcing.Stem
import InfinitaryCombinatorics.Forcing.PrefixNames
import InfinitaryCombinatorics.Forcing.TailValue

/-! Reading the union of the generic stems as a total Baire name.
A requirement put into a condition acts from its current length onwards. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Stem
variable {R : ℕ → ℕ → Prop}

noncomputable def generic (R : ℕ → ℕ → Prop) (n a : ℕ) : Completion (Poset R) :=
  ⨆ p : Poset R, ⨆ h : n < len p, ⨆ _ : digit p n h = a, cone p

theorem decides {p : Poset R} {n : ℕ} (hn : n < len p) :
    cone p ≤ generic R n (digit p n hn) :=
  le_iSup_of_le p (le_iSup_of_le hn (le_iSup_of_le rfl le_rfl))

theorem stable : PrefixNames.EndExtends (D := fun _ => ℕ) (len (R := R)) digit := by
  intro p q l
  exact ⟨l.1,l.2.2.1⟩

theorem read {p : Poset R} {n a : ℕ} (h : cone p ⊓ generic R n a ≠ ⊥) :
    ∃ q ≤ p, ∃ hn : n < len q, digit q n hn = a :=
  PrefixNames.read (len (R := R)) digit stable h

theorem Free.partition (free : Free R) : PartitionName (generic R) :=
  PrefixNames.partition (len (R := R)) digit stable free.lengthen

theorem forces_req {p : Poset R} {f : ℕ → ℕ} (hf : f ∈ req p) {n : ℕ}
    (l : len p ≤ n) (b : ℕ) (bad : ¬ R (f n) b) : cone p ≤ (generic R n b)ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra nz
  obtain ⟨q,qp,hn,rfl⟩ := read nz
  exact bad (qp.2.2.2 n l hn f hf)

/-- Every ground challenge is eventually met, with a condition-dependent
threshold. -/
theorem Free.meets (free : Free R) (f : ℕ → ℕ) :
    PartitionName (generic R) ∧
    tailValue (fun _ => R) (checkName _ f) (generic R) = ⊤ := by
  refine ⟨free.partition,?_⟩
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr (fun q _ => ?_)
  obtain ⟨r,rq,hr⟩ := promise q f
  refine ⟨r,rq,len r,le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_⟩
  by_cases e : f n = a
  · subst a
    exact (forces_req hr hn b bad).trans (compl_le_compl inf_le_right)
  simp [checkName,e]

end Stem

end InfinitaryCombinatorics.Forcing
