import Formalizations.CHBracket.RamseyRanks

/-!
# A membership test for the canonical ordinal pairing

All variables in the comparison predicates are ordinary variables of
the set language. Maximum is eliminated by a disjunction.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}} {n : ℕ}

theorem allK {P : Z → Prop} : (∀ z ∈ K κ, P z) ↔ ∀ i : Stage κ, P (idx i) := by
  refine ⟨fun h i => h _ (entry i),fun h z m => ?_⟩
  obtain ⟨i,rfl⟩ := entries.mp m
  exact h i

theorem exK {P : Z → Prop} : (∃ z ∈ K κ, P z) ↔ ∃ i : Stage κ, P (idx i) := by
  refine ⟨fun ⟨z,m,e⟩ => ?_,fun ⟨i,h⟩ => ⟨_,entry i,h⟩⟩
  obtain ⟨i,rfl⟩ := entries.mp m
  exact ⟨i,e⟩

def smaller (a b c d : Z) := (a ∈ c ∧ b ∈ c) ∨ (a ∈ d ∧ b ∈ d)

theorem smaller_iff (i j k l : Stage κ) :
    smaller (idx i) (idx j) (idx k) (idx l) ↔ max i j < max k l := by
  simp only [smaller,idx_lt,lt_max_iff,max_lt_iff]

def earlier (a b c d : Z) :=
  smaller a b c d ∨ ((¬ smaller c d a b ∧ ¬ smaller a b c d) ∧
    (a ∈ c ∨ a = c ∧ b ∈ d))

theorem earlier_iff (i j k l : Stage κ) :
    earlier (idx i) (idx j) (idx k) (idx l) ↔ precedes (i,j) (k,l) := by
  simp only [earlier,smaller_iff,idx_lt,idx_inj.eq_iff,order_iff,not_lt,
    le_antisymm_iff]

def item (X Y a x y : Z) := ZFSet.pair a x ∈ X ∧ ZFSet.pair a y ∈ Y

namespace Test

def small (x y u v : Fin n) : Test n :=
  .either (.both (.mem x u) (.mem y u)) (.both (.mem x v) (.mem y v))

def before (x y u v : Fin n) : Test n :=
  .either (small x y u v)
    (.both (.both (.neg (small u v x y)) (.neg (small x y u v)))
      (.either (.mem x u) (.both (.eq x u) (.mem y v))))

def atPair (X Y i x y : Fin n) : Test n := .both (.edge X i x) (.edge Y i y)

/-- At the innermost implication the parameters are
`y x i Y X K a p₁ p₂`, ordered from newest to oldest. -/
def rankPair : Test 4 :=
  .ex (.ex (.allIn 2 (.allIn 3 (.allIn 4
    (.thenP
      (.either (.both (.eq 2 6) (.both (.eq 1 7) (.eq 0 8)))
        (.both (.mem 2 6) (atPair 4 3 2 1 0)))
      (.both
        (.allIn 5 (.thenP (.mem 0 3)
          (.exIn 6 (.exIn 7 (.both (atPair 7 6 2 1 0) (before 1 0 4 3))))))
        (.allIn 5 (.allIn 6 (.thenP (before 1 0 3 2)
          (.exIn 7 (.both (.mem 0 5) (atPair 7 6 0 2 1))))))))))))

set_option maxHeartbeats 800000 in
theorem rankPair_eval {W : World} (s : RankSequences W κ) (u : ℵ₀ < κ) (a x y : Stage κ) :
    rankPair.eval W ![K κ,idx a,idx x,idx y] ↔ codec u (x,y) = a := by
  rw [← s.ranks u]
  change (∃ X ∈ W.U, ∃ Y ∈ W.U, ∀ i ∈ K κ, ∀ s ∈ K κ, ∀ t ∈ K κ,
    (i = idx a ∧ s = idx x ∧ t = idx y ∨ i ∈ idx a ∧ item X Y i s t) →
      (∀ j ∈ K κ, j ∈ i → ∃ v ∈ K κ, ∃ w ∈ K κ, item X Y j v w ∧ earlier v w s t) ∧
      (∀ v ∈ K κ, ∀ w ∈ K κ, earlier v w s t → ∃ j ∈ K κ, j ∈ i ∧ item X Y j v w)) ↔ _
  simp only [allK,exK,idx_lt,idx_inj.eq_iff,earlier_iff,enumerates,Prod.forall,Prod.exists,
    Prod.mk.injEq,lists,item]

theorem rankPair_iff (M : KModel κ) (u : ℵ₀ < κ) (a x y : Stage κ) :
    rankPair.eval M.W ![K κ,idx a,idx x,idx y] ↔ codec u (x,y) = a :=
  rankPair_eval M.sequences u a x y

end Test

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
