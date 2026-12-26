import Formalizations.CHBracket.ConcreteFront
import Formalizations.CHBracket.OmegaFusion

/-!
# Product decisions below a single condition

At a fixed level, all ordered pairs of faces with different first
words must be handled. The two refinements used to decide a product
colour can be pasted into the same condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {C : Type} [OrderBot Λ]

def Settled (B : ProductPartition (Full D) C) (g : Guard Λ) (q : Full D) : Prop :=
  ∀ a b : Assignment g.1 g.2, Apart a b →
    ∃ e, cone (Plan.face g.1 a q,Plan.face g.1 b q) ≤ B.val e

theorem Settled.down {B : ProductPartition (Full D) C} {g : Guard Λ} {q r : Full D}
    (le : Plan.Pure g q r) (h : Settled B g q) : Settled B g r := by
  intro a b l
  obtain ⟨e,he⟩ := h _ _ l
  exact ⟨e,(cone_mono (show (Plan.face g.1 a r,Plan.face g.1 b r) ≤
    (Plan.face g.1 a q,Plan.face g.1 b q) from ⟨le.keep _,le.keep _⟩)).trans he⟩

variable [WellFoundedLT Λ]

theorem settle (B : ProductPartition (Full D) C) (g : Guard Λ) (p : Full D) :
    ∃ q, Plan.Pure g p q ∧ Settled B g q := by
  let T := {x : Assignment g.1 g.2 × Assignment g.1 g.2 // Apart x.1 x.2}
  let pair (x : T) (q : Full D) := (Plan.face g.1 x.val.1 q,Plan.face g.1 x.val.2 q)
  let goal (x : T) (q : Full D) := ∃ e, cone (pair x q) ≤ B.val e
  have down (x : T) (q r : Full D) (le : Plan.Pure g q r) (h : goal x q) : goal x r := by
    obtain ⟨e,he⟩ := h
    have sub : pair x r ≤ pair x q := ⟨le.keep _,le.keep _⟩
    exact ⟨e,(cone_mono sub).trans he⟩
  have dense (x : T) (q : Full D) (_ : Plan.Pure g p q) :
      ∃ r, Plan.Pure g q r ∧ goal x r := by
    have l : cone (pair x q) ≤ ⨆ e, B.val e := le_top.trans_eq B.total.symm
    obtain ⟨⟨r,s⟩,le,e,ok⟩ := cone_le_iSup_iff.mp l _ le_rfl
    obtain ⟨t,lt,u,v⟩ := Plan.paste_pair q x.property r s le.1 le.2
    exact ⟨t,lt,e,(cone_mono (show pair x t ≤ (r,s) from ⟨u,v⟩)).trans ok⟩
  obtain ⟨q,l,h⟩ := (fronts D).tasks (p := p) (g := g) goal down dense
  exact ⟨q,l,fun a b e => h ⟨(a,b),e⟩⟩

structure Decisions (B : ProductPartition (Full D) C) where
  root : Full D
  guard : ℕ → Finset Λ
  grows : Monotone guard
  first : ∀ n, ⊥ ∈ guard n
  second : ∃ i : Λ, i ≠ ⊥ ∧ i ∈ guard 0
  decides : ∀ n, Settled B (guard n,n) root

theorem decisions [Nontrivial Λ] (B : ProductPartition (Full D) C) (r : Full D) :
    ∃ d : Decisions B, d.root ≤ r := by
  obtain ⟨i,hi⟩ := exists_ne (⊥ : Λ)
  obtain ⟨p,l,S,hS,info⟩ := Plan.omega_fusion r {⊥,i} (Settled B)
    (fun _ _ _ => Settled.down) (settle _)
  exact ⟨⟨p,S,hS,fun n => (info n).1 (by simp),
    ⟨i,hi,(info 0).1 (by simp)⟩,fun n => (info n).2.2⟩,l⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
