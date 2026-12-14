import InfinitaryCombinatorics.Invariants.Slaloms
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Borel maximal eventually different families: the coherence
alternative of Schrittesser, arXiv:1703.01806, §3.
We use a separate injection on each finite level and tag addresses with
their level, so the construction needs no computability of the coding. -/
namespace InfinitaryCombinatorics.MADTheory.BorelMED
open Set Invariants Cardinal
noncomputable section

abbrev Seq := ℕ → ℕ

def enc (n : ℕ) : (Fin n → ℕ) ↪ ℕ :=
  Classical.choice (show Nonempty ((Fin n → ℕ) ↪ ℕ) from
    (mk_le_aleph0_iff.mpr (inferInstance : Countable (Fin n → ℕ))).trans_eq mk_nat.symm)

def code (f : Seq) (n : ℕ) := enc n (fun i => f i.val)

def address (f : Seq) (n : ℕ) := 2 * Nat.pair n (code f n) + 1

def slots (f : Seq) := range (address f)

/-- A two-coordinate test: the two proposed codes have the prescribed
lengths and can be read on one branch. -/
def step (f : Seq) (n m : ℕ) :=
  n < m ∧ ∃ g : Seq, code g n = f n ∧ code g m = f m

def tips (f : Seq) := {n ∈ slots f | ¬ ∃ m ∈ slots f, step f n m}

variable {f g : Seq} {n m : ℕ}

theorem code_eq : code f n = code g n ↔ ∀ i < n, f i = g i := by
  constructor
  · exact fun he i hi => congrFun ((enc n).injective he) ⟨i,hi⟩
  exact fun h => congrArg (enc n) (funext fun i => h _ i.isLt)

theorem code_ed (ne : f ≠ g) : ED (code f) (code g) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact (finite_le_nat i).subset fun _ hm => le_of_not_gt fun lt => hi (code_eq.mp hm i lt)

theorem address_eq : address f n = address g m ↔ n = m ∧ code f n = code g m := by
  unfold address
  rw [Nat.add_right_cancel_iff,Nat.mul_right_inj (by decide : 2 ≠ 0),Nat.pair_eq_pair]

theorem slots_infinite (f : Seq) : (slots f).Infinite :=
  infinite_range_of_injective (fun _ _ he => (address_eq.mp he).1)

theorem slots_ad (ne : f ≠ g) : (slots f ∩ slots g).Finite := by
  apply ((code_ed ne).image (address f)).subset
  rintro _ ⟨⟨i,rfl⟩,j,hj⟩
  obtain ⟨rfl,he⟩ := address_eq.mp hj
  exact ⟨_,he.symm,rfl⟩

theorem even_free (f : Seq) (i : ℕ) : 2*i ∉ slots f := by
  rintro ⟨n,hn⟩
  unfold address at hn
  omega

theorem tip_agreement (f g : Seq) :
    {n ∈ tips f | f n = code g n}.Subsingleton := by
  have no (i j) (hi : i ∈ tips f) (hj : j ∈ tips f)
      (ei : f i = code g i) (ej : f j = code g j) (lt : i < j) : False :=
    hi.2 ⟨j,hj.1,lt,g,ei.symm,ej.symm⟩
  intro i hi j hj
  exact le_antisymm (le_of_not_gt (no j i hj.1 hi.1 hj.2 hi.2))
    (le_of_not_gt (no i j hi.1 hj.1 hi.2 hj.2))

/-- The union along any increasing sequence of compatible codes
is a single total real. -/
theorem branch {d : ℕ → ℕ} (next : ∀ i, step f (d i) (d (i+1))) :
    ∃ g : Seq, ∀ i, code g (d i) = f (d i) := by
  choose w hw using fun i => (next i).2
  have mono : StrictMono d := strictMono_nat_of_lt_succ fun i => (next i).1
  have agree (i j : ℕ) (le : i ≤ j) (k) (hk : k < d i) : w i k = w j k := by
    induction j,le using Nat.le_induction with
    | base => rfl
    | succ j hl ih =>
      exact ih.trans (code_eq.mp ((hw j).2.trans (hw (j+1)).1.symm) _ (hk.trans_le
        (mono.monotone (hl.trans (Nat.le_succ j)))))
  let g (k : ℕ) := w (k+1) k
  refine ⟨g,fun i => Eq.trans (code_eq.mpr ?_) (hw i).1⟩
  intro k hk
  rcases le_total i (k+1) with l | l
  · exact (agree i _ l k hk).symm
  exact agree _ i l k (lt_of_lt_of_le (Nat.lt_succ_self k) (mono.id_le _))

/-- If only finitely many tips remain, there is an infinite chain
in the tail. The coherent branch need not be the input real. -/
theorem untangled (fin : (tips f).Finite) :
    ∃ g : Seq, {n ∈ slots f | f n = code g n}.Infinite := by
  obtain ⟨k,hk⟩ := fin.bddAbove
  let P := {n : ℕ // n ∈ slots f ∧ k < n}
  obtain ⟨a,ha,lt⟩ := infinite_tail_point (slots_infinite f) (k+1)
  have go (i : P) : ∃ j : P, step f i.val j.val := by
    have tip : i.val ∉ tips f := fun h => (hk h).not_gt i.property.2
    obtain ⟨j,hj,he⟩ := not_not.mp (show ¬¬ ∃ j ∈ slots f, step f i.val j from
      fun hn => tip ⟨i.property.1,hn⟩)
    exact ⟨⟨j,hj,lt_trans i.property.2 he.1⟩,he⟩
  choose b hb using go
  let v : ℕ → P := Nat.rec ⟨a,ha,lt⟩ (fun _ i => b i)
  let d (i : ℕ) := (v i).val
  have next (i) : step f (d i) (d (i+1)) := hb (v i)
  obtain ⟨g,hg⟩ := branch next
  have mono : StrictMono d := strictMono_nat_of_lt_succ fun i => (next i).1
  refine ⟨g,(infinite_range_of_injective mono.injective).mono ?_⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨(v i).property.1,(hg i).symm⟩

end
end InfinitaryCombinatorics.MADTheory.BorelMED
