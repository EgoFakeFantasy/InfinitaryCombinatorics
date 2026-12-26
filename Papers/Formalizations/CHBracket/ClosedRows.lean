import Formalizations.CHBracket.ClosedSeries

/-!
# Reading each product row on the ccc factor

For a fixed closed part take the join of all right conditions that
already decide a specified entry. If no strengthening gives a total
row, the recursion builds an uncountable antichain on the right.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Easton
open Set Cardinal Forcing Cubical
open scoped Classical
noncomputable section

variable {Q Y : Type} [Preorder Q]

def sectionAt (p : Closed) (b : Completion (Closed × Q)) : Completion Q :=
  certified fun q => cone (p,q) ≤ b

theorem section_mono {p r : Closed} (l : r ≤ p) (b : Completion (Closed × Q)) :
    sectionAt p b ≤ sectionAt r b := by
  refine iSup_le fun q => iSup_le fun h => certify
    (D := fun t => cone (r,t) ≤ b) ?_
  exact (cone_mono (show (r,q) ≤ (p,q) from ⟨l,le_rfl⟩)).trans h

theorem section_disjoint (p : Closed) {a b : Completion (Closed × Q)} (h : a ⊓ b = ⊥) :
    sectionAt p a ⊓ sectionAt p b = ⊥ := by
  apply certified_anti
  rintro q r u v ⟨t,l,k⟩
  have ha := (cone_mono (show (p,t) ≤ (p,q) from ⟨le_rfl,l⟩)).trans u
  have hb := (cone_mono (show (p,t) ≤ (p,r) from ⟨le_rfl,k⟩)).trans v
  exact cone_pos _ (bot_unique ((le_inf ha hb).trans_eq h))

theorem section_total (cc : CCC Q) (p : Closed) {v : Y → Completion (Closed × Q)}
    (all : (⨆ x, v x) = ⊤) : ∃ r ≤ p, (⨆ x, sectionAt r (v x)) = ⊤ := by
  by_contra! bad
  let ok (r : Closed) (q : Q) := ∃ x, cone (r,q) ≤ v x
  have down (r s t) (l : s ≤ r) (h : ok r t) : ok s t := by
    obtain ⟨x,k⟩ := h
    exact ⟨x,(cone_mono (show (s,t) ≤ (r,t) from ⟨l,le_rfl⟩)).trans k⟩
  have step (r) (l : r ≤ p) (S : Set Q) (_ : S.Countable) (h : ∀ q ∈ S, ok r q) :
      ∃ s ≤ r, ∃ u, ok s u ∧ ∀ t ∈ S, ¬ Compatible t u := by
    let a := ⨆ x, sectionAt r (v x)
    have nz : aᶜ ≠ ⊥ := by simpa only [ne_eq,compl_eq_bot] using bad r l
    obtain ⟨_,⟨q,rfl⟩,k⟩ := cone_dense.2 _ nz
    have full : cone (r,q) ≤ ⨆ x, v x := le_top.trans_eq all.symm
    obtain ⟨⟨s,u⟩,⟨sr,uq⟩,x,hit⟩ := cone_le_iSup_iff.mp full (r,q) le_rfl
    refine ⟨s,sr,u,⟨x,hit⟩,?_⟩
    intro t m co
    obtain ⟨y,z⟩ := h t m
    have ta : cone t ≤ a := le_iSup_of_le y
      (certify (D := fun w => cone (r,w) ≤ v y) z)
    exact cone_compat.mpr co (bot_unique ((inf_le_inf ta ((cone_mono uq).trans k)).trans
      inf_compl_eq_bot.le))
  obtain ⟨_,_,s,_,anti⟩ := series p ok (fun x y => ¬ Compatible x y) step down
  have lt : #OmegaOne < ℵ₁ := cc.completion.indexed (v := fun i => cone (s i))
    (fun _ => cone_pos _) (by
      intro i j ne
      rcases ne.lt_or_gt with l|l
      · exact not_ne_iff.mp (mt cone_compat.mp (anti _ _ l))
      rw [inf_comm]
      exact not_ne_iff.mp (mt cone_compat.mp (anti _ _ l)))
  exact lt.ne size_one

theorem read_rows (cc : CCC Q) (p : Closed) {v : ℕ → Y → Completion (Closed × Q)}
    (h : PartitionName v) :
    ∃ r ≤ p, PartitionName (fun n x => sectionAt r (v n x)) := by
  choose f sub tot using fun (n : ℕ) (q : Closed) => section_total cc q (h.1 n)
  let u (n : ℕ) : Closed := Nat.rec p f n
  have dec : Antitone u := antitone_nat_of_succ_le fun n => sub n _
  obtain ⟨r,k,l⟩ := lower p u (fun i => dec (Nat.zero_le i)) dec
  refine ⟨r,k,fun n => top_unique ((tot n (u n)).ge.trans ?_),
    fun n x y ne => section_disjoint r (h.2 n x y ne)⟩
  exact iSup_mono fun x => section_mono (l (n+1)) (v n x)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Easton
