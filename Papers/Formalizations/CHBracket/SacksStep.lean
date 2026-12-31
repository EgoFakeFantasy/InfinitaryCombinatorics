import Formalizations.CHBracket.TreeNodes
import InfinitaryCombinatorics.Forcing.OrderProjection

/-!
# The Sacks step over an arbitrary forcing

A tree name assigns a Boolean value to each finite word. The root
has the value of the base condition. Every node has a Boolean cover
of incompatible pairs of successors. In particular no restriction to
ground-model perfect trees is used.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Trees

variable {H : Type} [Preorder H]

structure Step (H : Type) [Preorder H] where
  base : H
  tree : WordCode → Completion H
  empty : tree root = cone base
  short : ∀ {u v}, Shorter u v → tree v ≤ tree u
  perfect : ∀ u, tree u ≤ ⨆ d : Split u, tree (d.child false) ⊓ tree (d.child true)

namespace Step

instance : Preorder (Step H) where
  le p q := p.base ≤ q.base ∧ p.tree ≤ q.tree
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem below (p : Step H) (u) : p.tree u ≤ cone p.base :=
  (p.short (shorter_root _)).trans_eq p.empty

def all (p : H) : Step H where
  base := p
  tree _ := cone p
  empty := rfl
  short _ := le_rfl
  perfect _ := le_iSup_of_le (Classical.arbitrary _) (le_inf le_rfl le_rfl)

def restrict {p : Step H} {q : H} (l : q ≤ p.base) : Step H where
  base := q
  tree u := cone q ⊓ p.tree u
  empty := by rw [p.empty,inf_eq_left.mpr (cone_mono l)]
  short e := inf_le_inf_left _ (p.short e)
  perfect u := by
    have h := inf_le_inf_left (cone q) (p.perfect u)
    rw [inf_iSup_eq] at h
    exact h.trans (iSup_mono fun _ => le_inf
      (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (inf_le_right.trans inf_le_right)))

theorem projection : IsProjection (base (H := H)) where
  mono _ _ h := h.1
  dense p := ⟨all p,le_rfl⟩
  lift _ _ h := ⟨restrict h,⟨h,fun _ => inf_le_right⟩,le_rfl⟩

def query (p : Step H) (u : WordCode) : Option (Split u) → Completion H
  | none => (p.tree u)ᶜ
  | some d => p.tree (d.child false) ⊓ p.tree (d.child true)

theorem cover (p : Step H) (u : WordCode) : cone p.base ≤ ⨆ d, p.query u d :=
  le_top.trans (sup_compl_eq_top.symm.le.trans (sup_le
    ((p.perfect u).trans (iSup_le fun d => le_iSup_of_le (some d) le_rfl))
    (le_iSup_of_le none le_rfl)))

end Step

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
