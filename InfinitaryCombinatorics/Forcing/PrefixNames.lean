import InfinitaryCombinatorics.Forcing.Reading

/-! Read the union of finite prefixes in a preorder. The alphabet can
vary with the coordinate. No chain condition is required. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace PrefixNames
variable {P : Type u} [Preorder P] {D : ℕ → Type u}
    (len : P → ℕ) (digit : ∀ p n, n < len p → D n)

def EndExtends := ∀ ⦃p q⦄, p ≤ q → len q ≤ len p ∧
  ∀ n (h : n < len q) (h' : n < len p), digit p n h' = digit q n h

noncomputable def generic (n : ℕ) (a : D n) : Completion P :=
  ⨆ p : P, ⨆ h : n < len p, ⨆ _ : digit p n h = a, cone p

theorem decides {p : P} {n : ℕ} (hn : n < len p) :
    cone p ≤ generic len digit n (digit p n hn) :=
  le_iSup_of_le p (le_iSup_of_le hn (le_iSup_of_le rfl le_rfl))

theorem read (ext : EndExtends len digit) {p : P} {n : ℕ} {a : D n}
    (h : cone p ⊓ generic len digit n a ≠ ⊥) :
    ∃ q ≤ p, ∃ hn : n < len q, digit q n hn = a := by
  unfold generic at h
  obtain ⟨t,h⟩ := positive_inf_join h
  obtain ⟨ht,h⟩ := positive_inf_join h
  obtain ⟨e,h⟩ := positive_inf_join h
  obtain ⟨q,qp,qt⟩ := cone_compat.mp h
  exact ⟨q,qp,ht.trans_le (ext qt).1,((ext qt).2 _ ht _).trans e⟩

theorem partition (ext : EndExtends len digit) (dense : ∀ p n, ∃ q ≤ p, n < len q) :
    PartitionName (generic len digit) := by
  constructor
  · intro n
    apply top_unique
    apply Heyting.Regular.coe_le_coe.mp
    intro p _
    apply cone_le.mp
    refine cone_le_iSup_iff.mpr (fun q _ => ?_)
    obtain ⟨t,l,ht⟩ := dense q n
    exact ⟨t,l,_,decides len digit ht⟩
  intro n a b ne
  by_contra pos
  unfold generic at pos
  obtain ⟨p,pos⟩ := positive_inf_join pos
  obtain ⟨hp,pos⟩ := positive_inf_join pos
  obtain ⟨e,pos⟩ := positive_inf_join pos
  obtain ⟨q,qp,hq,f⟩ := read len digit ext (p := p) (a := a) (n := n)
    (ne_of_eq_of_ne (inf_comm _ _) pos)
  exact ne (f.symm.trans (((ext qp).2 _ hp hq).trans e))

end PrefixNames

end InfinitaryCombinatorics.Forcing
