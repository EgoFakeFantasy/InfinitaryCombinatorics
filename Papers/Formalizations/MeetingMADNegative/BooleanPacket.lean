import Formalizations.MeetingMADNegative.FrontPredense
import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.PrefixNames

/-!
# Boolean semantics of the actual weighted rich packet forcing

The preorder is the real stronger-condition relation proved above.
Its Boolean algebra is the library's regular-open completion, not an
abstract assumed forcing presentation. Finite decision is derived
from the genuine budgeted front and predensity theorem.
-/
namespace Formalizations.MeetingMADNegative

open InfinitaryCombinatorics.Forcing
open scoped ENNReal InfinitaryCombinatorics.Forcing
open Filter

instance {U E k w} : Preorder (BudgetTree U E k w) where
  le P Q := P.Stronger Q
  le_refl P := BudgetTree.Stronger.refl P
  le_trans _ _ _ := BudgetTree.Stronger.trans

abbrev PacketAlgebra (U : Ultrafilter ℕ) (E : Set (Set ℕ))
    (k : Node → ℕ) (w : Node → ℝ≥0∞) :=
  Completion (BudgetTree U E k w)

/-- The actual finite stem supplies the generic packet digit. -/
def stemDigit {U E k w} (T : BudgetTree U E k w) (n : ℕ)
    (hn : n < T.stem.length) : Packet := T.stem[n]

theorem stem_extends {U E k w} :
    PrefixNames.EndExtends (fun T : BudgetTree U E k w => T.stem.length)
      (stemDigit (U := U) (E := E) (k := k) (w := w)) := by
  intro P Q h
  have hp : Q.stem <+: P.stem := h.1.prefix
  exact ⟨hp.length_le,fun n hn hn' => (hp.getElem hn).symm⟩

theorem stem_length_dense {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E k w} (T : BudgetTree U E k w) (n : ℕ) :
    ∃ Q ≤ T, n < Q.stem.length := by
  obtain ⟨b,hb⟩ := T.exists_branch hu
  let t := T.stem++branchPrefix b (n+1)
  have ht : Reach T.succ T.stem t := Reach.extend_path Reach.root (hb (n+1))
  exact ⟨T.restrictStem t ht,T.restrictStem_stronger t ht,by
    change n < (T.stem++branchPrefix b (n+1)).length
    simp only [List.length_append,List.length_ofFn]
    omega⟩

noncomputable def genericPacket {U E k w} (n : ℕ) (Q : Packet) :
    PacketAlgebra U E k w :=
  PrefixNames.generic (fun T : BudgetTree U E k w => T.stem.length)
    stemDigit n Q

/-- The generic packet name is a literal partition name of the actual
regular-open completion. -/
theorem genericPacket_partition {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) {E k w} :
    PartitionName (genericPacket (U := U) (E := E) (k := k) (w := w)) :=
  PrefixNames.partition _ _ stem_extends (stem_length_dense hu)

theorem genericPacket_decides {U E k w} (T : BudgetTree U E k w)
    (n : ℕ) (hn : n < T.stem.length) :
    cone T ≤ genericPacket n (stemDigit T n hn) :=
  PrefixNames.decides (fun Q : BudgetTree U E k w => Q.stem.length)
    (stemDigit (U := U) (E := E) (k := k) (w := w)) (p := T) hn

/-- From a genuine finite-depth dense decision class, pure decision
holds in the actual Boolean completion, with an explicit grafted
condition and uniform-cost front receipt. -/
theorem BudgetTree.pure_decide_finite {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w)
    {α : Type} [Finite α] [Nonempty α]
    (v : α → PacketAlgebra U E k w) (total : (⨆ a, v a) = ⊤)
    (wf : ∀ t, w t < ∞) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ a, ∃ G : GraftedFront T (fun Q => cone Q ≤ v a) ε T.stem,
      cone G.tree ≤ v a := by
  classical
  have dense : ∀ P : BudgetTree U E k w, ∃ Q, Q.Stronger P ∧ ∃ a, cone Q ≤ v a := by
    intro P
    have h : cone P ≤ ⨆ a, v a := by rw [total]; exact le_top
    exact cone_le_iSup_iff.mp h P (BudgetTree.Stronger.refl P)
  have down : ∀ P Q : BudgetTree U E k w,
      Q.Stronger P → ∀ a, cone P ≤ v a → cone Q ≤ v a :=
    fun P Q h a hv => (cone_mono h).trans hv
  obtain ⟨a,⟨G⟩⟩ := T.budgeted_finite_front hu hs (fun a Q => cone Q ≤ v a)
    dense down wf he
  refine ⟨a,G,?_⟩
  apply cone_le_of_dense
  intro P hP
  obtain ⟨P',Q,hP',hQ,hQv⟩ := G.predense hu P hP
  exact ⟨P',hP',(cone_mono hQ).trans hQv⟩

/-- Actual finite-prefix Boolean decisions are dense, by ordinary
one-coordinate partition decisions. -/
theorem dense_prefix_decision {U E k w}
    (b : ℕ → ℕ) (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (hv : PartitionName v) (N : ℕ) (P : BudgetTree U E k w) :
    ∃ Q ≤ P, ∃ a : (j : ℕ) → Fin (b j+1), ∀ j < N, cone Q ≤ v j (a j) := by
  classical
  induction N generalizing P with
  | zero =>
      exact ⟨P,le_rfl,(fun j => ⟨0,Nat.zero_lt_succ _⟩),
        fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ N ih =>
      obtain ⟨R,hRP,a,ha⟩ := ih P
      have hjoin : cone R ≤ ⨆ x, v N x := by rw [hv.1]; exact le_top
      obtain ⟨Q,hQR,x,hx⟩ := cone_le_iSup_iff.mp hjoin R le_rfl
      let a' (j : ℕ) : Fin (b j+1) := if h : j=N then h.symm ▸ x else a j
      refine ⟨Q,hQR.trans hRP,a',?_⟩
      intro j hj
      by_cases h : j=N
      · subst j
        simpa [a'] using hx
      · have hj' : j<N := by omega
        simpa [a',h] using (cone_mono hQR).trans (ha j hj')

/-- Purely decide one finite prefix of a genuine bounded function name,
while retaining the selected uniform-budget leaf receipt. -/
theorem BudgetTree.pure_decide_prefix {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w) (b : ℕ → ℕ)
    (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (hv : PartitionName v) (N : ℕ)
    (wf : ∀ t, w t < ∞) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ a : (i : Fin N) → Fin (b i.val+1),
      ∃ G : GraftedFront T (fun Q => ∀ i : Fin N, cone Q ≤ v i.val (a i)) ε T.stem,
        ∀ i : Fin N, cone G.tree ≤ v i.val (a i) := by
  classical
  let α := (i : Fin N) → Fin (b i.val+1)
  let Dec : α → BudgetTree U E k w → Prop := fun a Q =>
    ∀ i : Fin N, cone Q ≤ v i.val (a i)
  have dense : ∀ P, ∃ Q, Q.Stronger P ∧ ∃ a, Dec a Q := by
    intro P
    obtain ⟨Q,hQ,a,ha⟩ := dense_prefix_decision b v hv N P
    exact ⟨Q,hQ,fun i => a i.val,fun i => ha i.val i.isLt⟩
  have down : ∀ P Q, Q.Stronger P → ∀ a, Dec a P → Dec a Q :=
    fun P Q h a ha i => (cone_mono h).trans (ha i)
  obtain ⟨a,⟨G⟩⟩ := T.budgeted_finite_front hu hs Dec dense down wf he
  refine ⟨a,G,?_⟩
  intro i
  apply cone_le_of_dense
  intro P hP
  obtain ⟨P',Q,hP',hQ,hQv⟩ := G.predense hu P hP
  exact ⟨P',hP',(cone_mono hQ).trans (hQv i)⟩

#print axioms genericPacket_partition
#print axioms BudgetTree.pure_decide_finite
#print axioms BudgetTree.pure_decide_prefix

end Formalizations.MeetingMADNegative

