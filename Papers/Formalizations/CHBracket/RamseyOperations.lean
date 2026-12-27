import Formalizations.CHBracket.RamseyGraphs

/-!
# Countably many arguments

Fix an enumeration of all countable tuples. Each coordinate of this
enumeration is a unary function. The graph of evaluating an operation
is obtained by matching all coordinates and composing with one more
unary function.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

theorem tuples (h : κ.IsInaccessible) :
    ∃ b : Stage κ → ℕ → Stage κ, Function.Surjective b := by
  let T := ℕ → Stage κ
  let D := fun i : Stage κ => ℕ → Iio i
  have small (i) : #(D i) < κ := by
    simpa only [D,mk_arrow,lift_id] using
      PCF.power_lt_limit h.isStrongLimit (MeasureAt.initial i) (mk_nat.trans_lt h.aleph0_lt)
  have size : #(Σ i, D i) ≤ κ := by
    rw [mk_sigma]
    refine (sum_le_mk_mul_iSup _).trans ?_
    rw [mk_ord_toType]
    exact (mul_le_mul_right (ciSup_le' fun i => (small i).le) _).trans_eq (mul_eq_self h.aleph0_lt.le)
  choose a ha using fun f : T => boundStage h.isRegular (mk_nat.trans_lt h.aleph0_lt) f
  let enc := fun f : T => (⟨a f,fun n => ⟨f n,ha f n⟩⟩ : Σ i, D i)
  have inj : Function.Injective enc :=
    fun _ _ eq => funext fun n => congrArg (fun u : Σ i, D i => (u.2 n).val) eq
  have p := (mk_le_of_injective inj).trans size
  obtain ⟨e⟩ : Nonempty (T ↪ Stage κ) := p.trans_eq (mk_ord_toType κ).symm
  have : Nonempty (Stage κ) := mk_ne_zero_iff.mp ((mk_ord_toType κ).trans_ne h.ne_zero)
  exact ⟨Function.invFun e,(Function.leftInverse_invFun e.injective).surjective⟩

namespace Measured

def matchesAt (f g : Stage κ → Stage κ) : Z :=
  ZFSet.pairSep (fun x y => ∃ z ∈ K κ, ZFSet.pair x z ∈ graph f ∧
    ZFSet.pair y z ∈ graph g) (K κ) (K κ)

theorem matches_iff {f g : Stage κ → Stage κ} {i j : Stage κ} :
    (idx i).pair (idx j) ∈ matchesAt f g ↔ f i = g j := by
  rw [matchesAt,ZFSet.mem_pairSep]
  simp only [exK,ZFSet.pair_inj,idx_inj.eq_iff,graph_iff]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,_,rfl,t⟩
    exact t.symm
  exact fun h => ⟨i,j,⟨rfl,rfl⟩,_,h,rfl⟩

variable (C : Measured κ)

theorem matching {f g : Stage κ → Stage κ} (a : f ∈ C.S) (b : g ∈ C.S) :
    matchesAt f g ∈ C.W.U := by
  let p : Test 5 := .exIn 2 (.both (.edge 4 2 0) (.edge 5 1 0))
  refine World.relation C.base C.base p ![K κ,graph f,graph g] ?_ (fun _ => ZFSet.mem_pairSep)
  intro i
  fin_cases i <;> [exact C.base;exact a;exact b]

theorem apply_operation (u : ℵ₀ < κ) {b : Stage κ → ℕ → Stage κ}
    (onto : Function.Surjective b) (cols : ∀ n, (fun i => b i n) ∈ C.S)
    (d : Operation κ) (values : (fun i => d (b i)) ∈ C.S)
    (f : ℕ → Stage κ → Stage κ) (a : ∀ n, f n ∈ C.S) :
    (fun i => d (fun n => f n i)) ∈ C.S := by
  let E (n : ℕ) := matchesAt (f n) (fun j => b j n)
  have m (n) : E n ∈ C.W.U := C.matching (a n) (cols n)
  obtain ⟨S,s,e⟩ := C.intersection (m 0) (mk_nat.trans_lt u) E m
  have row (i j : Stage κ) : (idx i).pair (idx j) ∈ S ↔ (fun n => f n i) = b j := by
    rw [e]
    exact ⟨fun w => funext fun n => matches_iff.mp (w.2 n),
      fun h => ⟨matches_iff.mpr (congrFun h 0),fun n => matches_iff.mpr (congrFun h n)⟩⟩
  let g := fun j => d (b j)
  let p : Test 5 := .exIn 2 (.both (.edge 4 2 0) (.edge 5 0 1))
  refine World.graph_of C.base p ![K κ,S,graph g] ?_ _ ?_
  · intro j
    fin_cases j <;> [exact C.base;exact s;exact values]
  intro i j
  change (∃ z ∈ K κ, (idx i).pair z ∈ S ∧ z.pair (idx j) ∈ graph g) ↔ _
  simp only [exK,row,graph_iff,g]
  constructor
  · rintro ⟨k,t,v⟩
    rw [t,v]
  intro v
  obtain ⟨k,t⟩ := onto (fun n => f n i)
  exact ⟨k,t.symm,by rw [t,v]⟩

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
