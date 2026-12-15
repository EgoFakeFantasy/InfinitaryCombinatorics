import InfinitaryCombinatorics.Forcing.CohenEDTrees
import InfinitaryCombinatorics.Forcing.EDCells

/-!
# Tree tightness via countable readings

Single-step consequences of Fischer–Switzer, *Tight eventually different
families*, end of Section 4 and Theorem 6.1. The conclusion is preservation
of tree tightness, not the stronger elementary-submodel or iteration
theorem. A Boolean disjunction guards tests at nodes not forced present.
-/
namespace InfinitaryCombinatorics.Forcing.EDNames
open MADTheory Set
variable {B : Type} [CompleteBooleanAlgebra B] {F : Set (ℕ → ℕ)}
  {p q : B} {v : List ℕ → B}

theorem PositiveTree.mono (h : PositiveTree F p v) (l : q ≤ p) :
    PositiveTree F q v :=
  ⟨fun t a => (inf_le_inf_right _ l).trans (h.closed t a),
   fun t => (inf_le_inf_right _ l).trans (h.pruned t),
   fun t H fin sub K sm => (inf_le_inf_right _ l).trans (h.escape t H fin sub K sm)⟩

/-- The test for a node that may be absent. -/
noncomputable def guardedRow (v : List ℕ → B) (t : List ℕ) (n m : ℕ) :=
  (v t)ᶜ ⊔ row v t n m

theorem PositiveTree.guarded (h : PositiveTree F p v) (t : List ℕ) (l : q ≤ p)
    (nz : q ≠ ⊥) : EDTrees.TailEscapes F (cells (guardedRow v t) q) := by
  intro H sub N
  by_cases mem : q ⊓ v t = ⊥
  · obtain ⟨m,hm⟩ := (H.finite_toSet.image (fun g => g N)).exists_notMem
    have le := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr mem)
    refine ⟨N, le_rfl, m, ?_, fun g hg eq => hm ⟨g,hg,eq.symm⟩⟩
    exact fun e => nz (bot_unique ((le_inf le_rfl (le.trans le_sup_left)).trans_eq e))
  · have out := (h.shadow_positive l).escapes (t := t) mem
    rw [← h.cells_row l] at out
    obtain ⟨n,hn,m,pt,miss⟩ := out H sub N
    exact ⟨n,hn,m,fun e => pt (bot_unique ((inf_le_inf_left _ le_sup_right).trans_eq e)),miss⟩

/-- Boolean value of dense diagonalization. The common witness appears
outside both the meet over trees and the meet over all their nodes. -/
noncomputable def diagValue (g : ℕ → ℕ) (v : List ℕ → B) :=
  ⨅ t, (v t)ᶜ ⊔ ⨆ n ≥ t.length, row v t n (g n)

theorem diagValue_iff {g : ℕ → ℕ} :
    p ≤ diagValue g v ↔ DiagonalBelow g p v := by
  simp only [diagValue, DiagonalBelow, le_iInf_iff]
  constructor
  · intro l t
    apply (inf_le_inf_right _ (l t)).trans
    rw [inf_sup_right,compl_inf_eq_bot,bot_sup_eq]
    exact inf_le_left
  · intro h t
    calc
      p = p ⊓ ((v t)ᶜ ⊔ v t) := by simp
      _ ≤ _ := by rw [inf_sup_left]; exact sup_le_sup inf_le_right (h t)

def TreePreserved (B : Type) [CompleteBooleanAlgebra B] (F : Set (ℕ → ℕ)) : Prop :=
  ∀ w : ℕ → List ℕ → B, ∀ p : B, (∀ i, PositiveTree F p (w i)) →
    p ≤ ⨆ g ∈ F, ⨅ i, diagValue g (w i)

theorem treePreserved_of_readings (h : TightED F)
    (read : ∀ w : ℕ → ℕ → ℕ → B, ∀ p : B, p ≠ ⊥ →
      ∃ J : Type, Countable J ∧ Nonempty J ∧ Nonempty (Reading p w J)) :
    TreePreserved B F := by
  intro w p pos
  let z := ⨆ g ∈ F, ⨅ i, diagValue g (w i)
  refine (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (show p ⊓ zᶜ = ⊥ from ?_))).trans_eq (compl_compl _)
  by_contra ne
  obtain ⟨e,sur⟩ := exists_surjective_nat (ℕ × List ℕ)
  let tests (k : ℕ) := guardedRow (w (e k).1) (e k).2
  obtain ⟨J,ct,inh,⟨R⟩⟩ := read tests _ ne
  obtain ⟨q,l,nz,g,hg,hit⟩ := R.hits_relations h.stronglyMADED
    (fun k j => (pos (e k).1).guarded _ ((R.sub j).trans inf_le_left) (R.nz j))
  have yes : q ≤ z := by
    refine le_iSup_of_le g (le_iSup_of_le hg (le_iInf fun i => le_iInf fun t => ?_))
    obtain ⟨k,hk⟩ := sur (i,t)
    have r := hit k
    simp only [tests,hk] at r
    refine (r.trans (iInf_le _ t.length)).trans (iSup_le fun n => iSup_le fun hn => ?_)
    have hi : row (w i) t n (g n) ≤ ⨆ m ≥ t.length, row (w i) t m (g m) :=
      le_iSup_of_le n (le_iSup_of_le hn le_rfl)
    exact sup_le_sup le_rfl hi
  exact nz (bot_unique ((le_inf yes (l.trans inf_le_right)).trans inf_compl_eq_bot.le))

end InfinitaryCombinatorics.Forcing.EDNames
