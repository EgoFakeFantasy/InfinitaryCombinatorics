import InfinitaryCombinatorics.Forcing.Boolean.SlalomCode
import InfinitaryCombinatorics.Forcing.Boolean.Ultra
import InfinitaryCombinatorics.Forcing.Boolean.Cardinals

/-! An internal sequence of infinite subsets of ω is represented by its
incidence relation. Each row is repaired on its own validity region. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]


section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
set_predicate InfiniteRow_d / infiniteRow_m (w x n) in M using I :=
  ⟪∀ k ∈ w, ∃ a ∈ w, ¬ a ∈ k ∧ Formula.satisfies_orderedPairMem_iff(n,a,x)⟫

set_predicate InfiniteRows_d / infiniteRows_m (w x) in M using I :=
  ⟪(Formula.satisfies_isRelation_iff(x) ∧
    ∀ n a, Formula.satisfies_orderedPairMem_iff(n,a,x) → n ∈ w ∧ a ∈ w) ∧
    ∀ n ∈ w, infiniteRow_sat_l(w,x,n)⟫

set_predicate CutsRows_d / cutsRows_m (w x s) in M using I :=
  ⟪∀ n ∈ w,
    (∀ k ∈ w, ∃ a ∈ w, ¬ a ∈ k ∧ Formula.satisfies_orderedPairMem_iff(n,a,x) ∧ a ∈ s) ∧
    (∀ k ∈ w, ∃ a ∈ w, ¬ a ∈ k ∧ Formula.satisfies_orderedPairMem_iff(n,a,x) ∧ ¬ a ∈ s)⟫
end

def rowBits (x n : Name B) (a : ℕ) := entry n (num a) x
theorem infinite_row_reads (x n : Name B) :
    Reads (infiniteValue (rowBits x n)) (fun V =>
      InfiniteRow_d V.pairs (V.proj naturals) (V.proj x) (V.proj n)) :=
  read_often (p := fun a => entry n a x)
    (R := fun V a => V.model.PairMember V.pairs (V.proj n) a (V.proj x))
    (fun a => entry_reads n a x)

def rowsRegion (x : Name B) := value (args naturals x) (infiniteRows_m (.bound 0) (.bound 1))
theorem rows_reads (x : Name B) :
    Reads (rowsRegion x) (fun V => InfiniteRows_d V.pairs (V.proj naturals) (V.proj x)) := by
  intro V
  unfold rowsRegion
  rw [← V.truth,infiniteRows_sat_l V.pairs]
  rfl

def repairRows (x : Name B) (n : ℕ) := completeBits (fiber x n)

def sequenceCode : FullCode B (fun v : ℕ → ℕ → B => ∀ n, InfiniteName (v n)) where
  obj V := InfiniteRows_d V.pairs (V.proj naturals)
  region := rowsRegion
  read := rows_reads
  encode := graph
  valid V v hv := by
    refine ⟨V.graph_on _,?_⟩
    apply (Reads.allOf num (p := fun n => infiniteValue (rowBits (graph v) n))
      (R := fun W => InfiniteRow_d W.pairs (W.proj naturals) (W.proj (graph v)))
      (infinite_row_reads _) V).mp
    refine V.mono V.top (le_iInf fun n => ?_)
    change ⊤ ≤ infiniteValue (rows (graph v) n)
    rw [rows_graph,infiniteValue_iff.mpr (hv n)]
  repair := repairRows
  total x n := complete_infinite _
  recover U x hx := by
    apply U.relation_eq _ _ hx.1 (U.graph_on _) ((rows_reads _ U).mpr hx)
    intro n m V hv
    have large := ((rows_reads _ V).mp hv).2 _ (V.num_mem n)
    have pos : V.holds (infiniteValue (rows x n)) := (infinite_row_reads _ _ V).mpr large
    rw [rows_graph,repairRows,completeBits,fiber,bits_real,V.sup,V.compl]
    simp [pos]

def subsetCode : FullCode B (fun _ : ℕ → B => True) where
  obj V x := V.model.MemberSubset x (V.proj naturals)
  region x := contained x naturals
  read _ := contained_reads _ _
  encode := real
  valid V _ _ := V.real_subset _
  repair := bits
  total _ := trivial
  recover U x hx := U.real_of_subset x hx

def omegaSplitCode : RelationCode (sequenceCode (B := B)) subsetCode (fun v s => ⨅ n, splits (v n) s) where
  rel V := CutsRows_d V.pairs (V.proj naturals)
  event x s := ⨅ n, splits (rows x n) (bits s)
  read x s := by
    let R := fun (V : Point B) n =>
      (∀ k, V.model.mem k (V.proj naturals) → ∃ a, V.model.mem a (V.proj naturals) ∧
        ¬ V.model.mem a k ∧ V.model.PairMember V.pairs n a (V.proj x) ∧ V.model.mem a (V.proj s)) ∧
      (∀ k, V.model.mem k (V.proj naturals) → ∃ a, V.model.mem a (V.proj naturals) ∧
        ¬ V.model.mem a k ∧ V.model.PairMember V.pairs n a (V.proj x) ∧ ¬ V.model.mem a (V.proj s))
    apply Reads.allOf num (p := fun n => splits (rowBits x n) (bits s)) (R := R)
    intro n
    exact (read_often (p := fun a => entry n a x ⊓ Name.mem a s)
      (R := fun V a => V.model.PairMember V.pairs (V.proj n) a (V.proj x) ∧ V.model.mem a (V.proj s))
      (fun a => (entry_reads n a x).conj (Reads.mem a s))).conj
      (read_often (p := fun a => entry n a x ⊓ (Name.mem a s)ᶜ)
        (R := fun V a => V.model.PairMember V.pairs (V.proj n) a (V.proj x) ∧ ¬ V.model.mem a (V.proj s))
        (fun a => (entry_reads n a x).conj (Reads.mem a s).neg))
  eval x y _ _ := by simp only [sequenceCode,subsetCode,rows_graph,bits_real]

end InfinitaryCombinatorics.Forcing.Boolean
