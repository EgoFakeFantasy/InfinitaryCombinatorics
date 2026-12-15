import InfinitaryCombinatorics.Forcing.CohenED

/-!
# A countable cell test for preservation of strongly MAD functions

A version of the local matching argument for the Sacks and Miller
cases of Raghavan, *Maximal almost disjoint families of functions*,
Definitions 26, 44 and the conclusion on strong indestructibility
following from Theorem 52. We do not assume the names are ground
functions or their possible values on a condition are uniformly finite.
-/
namespace InfinitaryCombinatorics.Forcing.EDNames
open MADTheory Invariants Set

variable {B : Type} [CompleteBooleanAlgebra B] {F : Set (ℕ → ℕ)}
  {w : ℕ → ℕ → ℕ → B} {p : B}

/-- The cells for a specific sequence of names need not form an
order-dense subset. Countably many dense tests *inside them* must
have one genuine nonzero realization. -/
structure Reading (p : B) (w : ℕ → ℕ → ℕ → B) (J : Type) where
  val : J → B
  nz : ∀ j, val j ≠ ⊥
  sub : ∀ j, val j ≤ p
  desc : J → J → Prop
  read : ∀ j i n m, val j ⊓ w i n m ≠ ⊥ → ∃ k, desc k j ∧ val k ≤ w i n m
  fuse : ∀ d : ℕ → B, (∀ n j, ∃ k, desc k j ∧ val k ≤ d n) →
    ∃ q ≤ p, q ≠ ⊥ ∧ ∀ n, q ≤ d n

/-- Relation names need not represent functions. Arbitrary positive
relations, one per test, suffice for the fusion. -/
theorem Reading.hits_relations {J : Type} [Countable J] (R : Reading p w J)
    (h : StronglyMADED F) (out : ∀ i j, EDTrees.TailEscapes F (cells (w i) (R.val j))) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ g ∈ F, ∀ i, q ≤ agree (w i) g := by
  obtain ⟨g,hg,meets⟩ := h.relations (fun a : ℕ × J => cells (w a.1) (R.val a.2))
    (fun a => out a.1 a.2)
  let d (n : ℕ) := ⨆ m ≥ n.unpair.2, w n.unpair.1 m (g m)
  have hit (n j) : ∃ k, R.desc k j ∧ R.val k ≤ d n := by
    obtain ⟨m,mn,pt⟩ := meets (n.unpair.1,j) n.unpair.2
    obtain ⟨k,l,b⟩ := R.read j n.unpair.1 m (g m) pt
    exact ⟨k,l,le_iSup_of_le m (le_iSup_of_le mn b)⟩
  obtain ⟨q,l,nz,got⟩ := R.fuse d hit
  exact ⟨q,l,nz,g,hg,fun i => le_iInf fun m => by
    simpa only [d,Nat.unpair_pair] using got (Nat.pair i m)⟩

theorem Reading.hits {J : Type} [Countable J] (R : Reading p w J)
    (h : StronglyMADED F) (hw : ∀ i, PartitionName (w i))
    (pos : ∀ i, Positive F p (w i)) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ g ∈ F, ∀ i, q ≤ agree (w i) g :=
  R.hits_relations h (fun i j => (pos i).escapes (hw i) (R.nz j) (R.sub j))

/-- Boolean strength: the old witness is under the name quantifier and
inside the join. It may vary between incompatible conditions. -/
def Preserved (B : Type) [CompleteBooleanAlgebra B] (F : Set (ℕ → ℕ)) : Prop :=
  ∀ w : ℕ → ℕ → ℕ → B, (∀ i, PartitionName (w i)) →
  ∀ p, (∀ i, Positive F p (w i)) → p ≤ ⨆ g ∈ F, ⨅ i, agree (w i) g

theorem preserved_of_readings (h : StronglyMADED F)
    (read : ∀ w : ℕ → ℕ → ℕ → B, ∀ p : B, p ≠ ⊥ →
      ∃ J : Type, Countable J ∧ Nonempty J ∧ Nonempty (Reading p w J)) :
    Preserved B F := by
  intro w hw p pos
  let z := ⨆ g ∈ F, ⨅ i, agree (w i) g
  refine (le_compl_iff_disjoint_right.mpr
    (disjoint_iff.mpr (show p ⊓ zᶜ = ⊥ from ?_))).trans_eq (compl_compl _)
  by_contra ne
  obtain ⟨J,ct,inh,⟨R⟩⟩ := read w _ ne
  obtain ⟨q,l,nz,g,hg,hit⟩ := R.hits h hw (fun i H sub => inf_le_left.trans (pos i H sub))
  have yes : q ≤ z := le_iSup_of_le g (le_iSup_of_le hg (le_iInf hit))
  exact nz (bot_unique ((le_inf yes (l.trans inf_le_right)).trans inf_compl_eq_bot.le))

theorem Preserved.maximal (keep : Preserved B F) {v : ℕ → ℕ → B}
    (hv : PartitionName v) : (⨅ f : F, tailValue different (checkName B f.val) v) = ⊥ := by
  let p := ⨅ f : F, tailValue different (checkName B f.val) v
  have ed (f) (hf : f ∈ F) : p ≤ tailValue different (checkName B f) v :=
    iInf_le _ (⟨f,hf⟩ : F)
  have h := keep (fun _ => v) (fun _ => hv) p (fun _ => positive_of_ed ed)
  have z : p ≤ pᶜ := by
    refine h.trans (iSup_le fun f => iSup_le fun hf => ?_)
    have m := ed f hf
    rw [different_eq] at m
    exact (iInf_le _ 0).trans (le_compl_iff_le_compl.mp m)
  exact bot_unique ((le_inf le_rfl z).trans inf_compl_eq_bot.le)

end InfinitaryCombinatorics.Forcing.EDNames
