import Formalizations.MeetingMADNegative.RankFront
import Formalizations.MeetingMADNegative.BudgetFusion

/-!
# Branchwise uniform tail bound for the actual packet trees

No Baire-category theorem is used as a black box.  If every deeper stem
has a branch with tail cost > epsilon, choose a finite costly extension
at each step, then assemble the nested literal packet prefixes into ONE
branch of infinite total cost, contradicting the branchwise budget.
-/
namespace Formalizations.MeetingMADNegative

open scoped ENNReal BigOperators

def ValidPath (S : Node → Set Packet) : Node → List Packet → Prop
  | _, [] => True
  | t, Q::q => Q ∈ S t ∧ ValidPath S (child t Q) q

theorem validPath_append {S : Node → Set Packet} {t : Node} (p q : List Packet) :
    ValidPath S t (p++q) ↔ ValidPath S t p ∧ ValidPath S (t++p) q := by
  induction p generalizing t with
  | nil => simp [ValidPath]
  | cons Q ps ih =>
      simp only [List.cons_append,ValidPath,ih,child,List.append_assoc]
      tauto

theorem ValidPath.mono_prefix {S : Node → Set Packet} {t : Node} {p q : List Packet}
    (h : ValidPath S t q) (hp : p <+: q) : ValidPath S t p := by
  obtain ⟨r,hr⟩ := hp
  subst q
  exact (validPath_append p r).mp h |>.1

abbrev branchPrefix (b : ℕ → Packet) (n : ℕ) : List Packet :=
  List.ofFn (fun i : Fin n => b i.val)

theorem branchPrefix_len (b : ℕ → Packet) (n : ℕ) :
    (branchPrefix b n).length = n := List.length_ofFn

theorem branchPrefix_succ (b : ℕ → Packet) (n : ℕ) :
    branchPrefix b (n+1) = branchPrefix b n ++ [b n] := by
  unfold branchPrefix
  rw [List.ofFn_succ']
  simp

theorem branchPrefix_prefix (b : ℕ → Packet) {n m : ℕ} (h : n ≤ m) :
    branchPrefix b n <+: branchPrefix b m := by
  induction h with
  | refl => exact ⟨[],by simp⟩
  | @step m hm ih =>
      rw [branchPrefix_succ]
      exact ih.trans (List.prefix_append _ _)

/-- All its literal finite prefixes are valid, including the stem. -/
def IsPacketBranch (S : Node → Set Packet) (root : Node) (b : ℕ → Packet) : Prop :=
  ∀ n, ValidPath S root (branchPrefix b n)

noncomputable def pathCost (c : Node → ℝ≥0∞) : Node → List Packet → ℝ≥0∞
  | _, [] => 0
  | t, Q::p => c t + pathCost c (child t Q) p

theorem pathCost_append (c : Node → ℝ≥0∞) (t : Node) (p q : List Packet) :
    pathCost c t (p++q) = pathCost c t p + pathCost c (t++p) q := by
  induction p generalizing t with
  | nil => simp [pathCost]
  | cons Q ps ih =>
      simp only [List.cons_append,pathCost,ih,child,List.append_assoc,List.nil_append,add_assoc]

theorem pathCost_prefix (c : Node → ℝ≥0∞) (t : Node) (b : ℕ → Packet) (n : ℕ) :
    pathCost c t (branchPrefix b n) =
      ∑ i ∈ Finset.range n, c (t++branchPrefix b i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [branchPrefix_succ,pathCost_append,ih,Finset.sum_range_succ]
      simp only [pathCost,add_zero]

noncomputable def branchCost (c : Node → ℝ≥0∞) (t : Node) (b : ℕ → Packet) : ℝ≥0∞ :=
  ∑' n, c (t++branchPrefix b n)

theorem finite_path_cost_le (c : Node → ℝ≥0∞) (t : Node) (b : ℕ → Packet) (n : ℕ) :
    pathCost c t (branchPrefix b n) ≤ branchCost c t b := by
  rw [pathCost_prefix]
  exact sum_le_tsum (Finset.range n)

theorem costly_finite_prefix (c : Node → ℝ≥0∞) (t : Node) (b : ℕ → Packet)
    {ε : ℝ≥0∞} (h : ε < branchCost c t b) :
    ∃ n, ε < pathCost c t (branchPrefix b n) := by
  unfold branchCost at h
  rw [ENNReal.tsum_eq_iSup_nat] at h
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp h
  exact ⟨n,by rwa [pathCost_prefix]⟩

/-- A coherent sequence of increasingly long finite packet prefixes has
one actual infinite branch having every one as its literal prefix. -/
theorem nested_packet_branch (P : ℕ → List Packet)
    (hlen : ∀ n, n ≤ (P n).length)
    (hstep : ∀ n, P n <+: P (n+1)) :
    ∃ b : ℕ → Packet, ∀ n, branchPrefix b (P n).length = P n := by
  have hmono : ∀ {n m}, n ≤ m → P n <+: P m := by
    intro n m h
    induction h with
    | refl => exact ⟨[],by simp⟩
    | @step m hm ih => exact ih.trans (hstep m)
  let b : ℕ → Packet := fun n => (P (n+1))[n]'(by have hh := hlen (n+1); omega)
  refine ⟨b,?_⟩
  intro n
  apply List.ext_getElem (branchPrefix_len b (P n).length)
  intro i hi hi'
  change (List.ofFn (fun j : Fin (P n).length => b j.val))[i] = (P n)[i]
  rw [List.getElem_ofFn]
  change (P (i+1))[i]'(by have hh := hlen (i+1); omega) = (P n)[i]
  by_cases hn : i+1 ≤ n
  · exact (hmono hn).getElem (by have hh := hlen (i+1); omega)
  · exact ((hmono (show n ≤ i+1 by omega)).getElem hi').symm

def iteratePaths {S : Node → Set Packet} {root : Node}
    (q : {p : List Packet // ValidPath S root p} → List Packet)
    (hq : ∀ p, ValidPath S (root++p.val) (q p)) :
    ℕ → {p : List Packet // ValidPath S root p}
  | 0 => ⟨[],trivial⟩
  | n+1 =>
      ⟨(iteratePaths q hq n).val ++ q (iteratePaths q hq n),
       (validPath_append _ _).mpr ⟨(iteratePaths q hq n).property,hq (iteratePaths q hq n)⟩⟩
/-- The actual deeper-stem uniform budget lemma. The empty-branch case
is permitted; a rich condition will separately guarantee a branch. -/
theorem uniform_tail_budget (S : Node → Set Packet) (c : Node → ℝ≥0∞)
    (root : Node) (ε : ℝ≥0∞) (he : 0 < ε)
    (finite : ∀ b, IsPacketBranch S root b → branchCost c root b < ⊤) :
    ∃ p : List Packet, ValidPath S root p ∧
      ∀ b, IsPacketBranch S (root++p) b → branchCost c (root++p) b ≤ ε := by
  classical
  by_contra hn
  have hbad : ∀ p : {p : List Packet // ValidPath S root p},
      ∃ q : List Packet, ValidPath S (root++p.val) q ∧ ε < pathCost c (root++p.val) q := by
    intro p
    by_contra hno
    apply hn
    refine ⟨p.val,p.property,?_⟩
    intro b hb
    by_contra hcost
    obtain ⟨n,hh⟩ := costly_finite_prefix c (root++p.val) b (lt_of_not_ge hcost)
    exact hno ⟨branchPrefix b n,hb n,hh⟩
  choose q hq hcost using hbad
  let P := iteratePaths q hq
  have hsucc (n : ℕ) : (P (n+1)).val = (P n).val ++ q (P n) := rfl
  have hstep (n : ℕ) : (P n).val <+: (P (n+1)).val := by
    rw [hsucc]
    exact List.prefix_append _ _
  have hne (p : {p : List Packet // ValidPath S root p}) : q p ≠ [] := by
    intro heq
    have hh := hcost p
    rw [heq] at hh
    simp [pathCost] at hh
  have hlen : ∀ n, n ≤ (P n).val.length := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        rw [hsucc,List.length_append]
        have hp : (q (P n)).length ≠ 0 := fun h => hne (P n) (List.length_eq_zero_iff.mp h)
        omega
  obtain ⟨b,hb⟩ := nested_packet_branch (fun n => (P n).val) hlen hstep
  have hbvalid : IsPacketBranch S root b := by
    intro n
    exact ValidPath.mono_prefix (q := (P n).val) (P n).property
      (by rw [← hb n]; exact branchPrefix_prefix b (hlen n))
  have hacc : ∀ n : ℕ, (n : ℝ≥0∞)*ε ≤ pathCost c root (P n).val := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [hsucc,pathCost_append,Nat.cast_succ,add_mul,one_mul]
        exact add_le_add ih (hcost (P n)).le
  have ht := finite b hbvalid
  obtain ⟨n,hn'⟩ := ENNReal.exists_nat_mul_gt he.ne' ht.ne
  have hl := finite_path_cost_le c root b (P n).val.length
  rw [hb n] at hl
  exact (not_lt_of_ge ((hacc n).trans hl)) hn'

#print axioms nested_packet_branch
#print axioms uniform_tail_budget

end Formalizations.MeetingMADNegative



