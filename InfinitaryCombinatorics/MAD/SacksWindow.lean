import Mathlib.Topology.Perfect
import InfinitaryCombinatorics.MAD.FiniteSquare
import InfinitaryCombinatorics.MAD.SacksNewReal

/-!
# A compactification test for reduction to the Sacks trace

A direct proof for the application in Hrušák–García Ferreira,
*Ordering MAD families a la Katětov*, Corollary 5.6, JSL 68 (2003).
Instead of selecting a countable dense subset of a real interval,
split open neighbourhoods in the ambient compact space. No metric or
countability assumption on the compactification is needed.
-/

namespace InfinitaryCombinatorics.Forcing.Sacks
open Set SetIdeal

namespace TraceWindow

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable {K : Set X}

private abbrev Piece (K : Set X) := {U : Set X // IsOpen U ∧ (U ∩ K).Nonempty}

private theorem split (h : Preperfect K) (U : Piece K) :
    ∃ L R : Piece K, L.val ⊆ U.val ∧ R.val ⊆ U.val ∧ Disjoint (closure L.val) (closure R.val) := by
  obtain ⟨x,hx,hk⟩ := U.property.2
  obtain ⟨y,⟨hy,hy'⟩,ne⟩ := preperfect_iff_nhds.mp h x hk _ (U.property.1.mem_nhds hx)
  obtain ⟨l,lx,lo,r,ry,ro,d⟩ := exists_open_nhds_disjoint_closure ne.symm
  exact ⟨⟨l ∩ U.val,lo.inter U.property.1,x,⟨lx,hx⟩,hk⟩,
    ⟨r ∩ U.val,ro.inter U.property.1,y,⟨ry,hy⟩,hy'⟩,inter_subset_right,inter_subset_right,
    d.mono (closure_mono inter_subset_left) (closure_mono inter_subset_left)⟩

private theorem build (h : Preperfect K) (O : Set X) (ho : IsOpen O) (ne : (O ∩ K).Nonempty) :
    ∃ T : List Bool → Set X, T [] = O ∧ (∀ s, IsOpen (T s) ∧ (T s).Nonempty) ∧
      (∀ s i, T (i :: s) ⊆ T s) ∧
      ∀ s i j, i ≠ j → Disjoint (closure (T (i :: s))) (closure (T (j :: s))) := by
  choose L R l r fork using split h
  let start : Piece K := ⟨O,ho,ne⟩
  let W : List Bool → Piece K :=
    List.rec (motive := fun _ => Piece K) start (fun i _ u => if i then L u else R u)
  have eq (i : Bool) (s : List Bool) :
      W (i :: s) = if i then L (W s) else R (W s) := rfl
  refine ⟨fun s => (W s).val,rfl,fun s =>
    ⟨(W s).property.1,(W s).property.2.mono inter_subset_left⟩,?_,?_⟩
  · intro s i
    cases i
    · exact r (W s)
    · exact l (W s)
  intro s i j diff
  change Disjoint (closure (W (i :: s)).val) (closure (W (j :: s)).val)
  rw [eq,eq]
  cases i <;> cases j
  · exact (diff rfl).elim
  · exact (fork (W s)).symm
  · exact fork (W s)
  · exact (diff rfl).elim

variable {T : List Bool → Set X} {u : ℕ → X} {f : List Bool → ℕ}

omit [T2Space X] in
private theorem cluster (down : ∀ s i, T (i :: s) ⊆ T s) (cell : ∀ s, u (f s) ∈ T s)
    {b : Set ℕ} {x : Space} (hit : x ∈ visits (f ⁻¹' b)) :
    ∃ y ∈ closure (u '' b), ∀ n, y ∈ closure (T (PiNat.res x n)) := by
  let U (n : ℕ) := T (PiNat.res x n)
  have dec : Antitone U := antitone_nat_of_succ_le fun n => down _ _
  let V (n : ℕ) := closure (u '' b) ∩ closure (U n)
  have cl (n) : IsClosed (V n) := isClosed_closure.inter isClosed_closure
  have live (m : ℕ) : (V m).Nonempty := by
    obtain ⟨n,le,hn⟩ := hit m
    exact ⟨u (f (PiNat.res x n)),subset_closure (mem_image_of_mem u (show f (PiNat.res x n) ∈ b from hn)),
      subset_closure (dec le (cell (PiNat.res x n)))⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed V
    (fun n => inter_subset_inter Subset.rfl (closure_mono (dec (Nat.le_succ n))))
    live (cl 0).isCompact cl
  exact ⟨y,(mem_iInter.mp hy 0).1,fun n => (mem_iInter.mp hy n).2⟩

omit [T2Space X] [CompactSpace X] in
private theorem unique_path
    (fork : ∀ s i j, i ≠ j → Disjoint (closure (T (i :: s))) (closure (T (j :: s))))
    {x y : Space} {z : X}
    (hx : ∀ n, z ∈ closure (T (PiNat.res x n))) (hy : ∀ n, z ∈ closure (T (PiNat.res y n))) :
    x = y := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq : PiNat.res x n = PiNat.res y n := PiNat.res_eq_res.mpr fun _ lt => ih _ lt
    have a := hx (n+1)
    rw [PiNat.res_succ,eq] at a
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (fork _ _ _ ne) a (hy (n+1))

/-- The visits to each small set inject into its own countable
closure. The tree and labels are chosen once for the entire ideal. -/
theorem reduction_on {J : SetIdeal ℕ} (dense : DenseRange u)
    (small : ∀ a : Set ℕ, J.Small (· ∈ a) → (closure (u '' a)).Countable)
    (h : Preperfect K) {O : Set X} (ho : IsOpen O) (ne : (O ∩ K).Nonempty) :
    ∃ a : List Bool → ℕ, (∀ s, u (a s) ∈ O) ∧ KatetovMap J trace a := by
  classical
  obtain ⟨U,start,op,down,fork⟩ := build h O ho ne
  have below (s) : U s ⊆ O := by
    induction s with
    | nil => exact start.subset
    | cons i s ih => exact (down s i).trans ih
  have pick (s : List Bool) : ∃ i, u i ∈ U s := by
    obtain ⟨_,ha,i,rfl⟩ := dense_iff_inter_open.mp dense _ (op s).1 (op s).2
    exact ⟨i,ha⟩
  choose a cell using pick
  refine ⟨a,fun s => below s (cell s),fun b hb => trace_small.mpr ?_⟩
  have point (x : Space) : ∃ y : X, x ∈ visits (a ⁻¹' b) →
      y ∈ closure (u '' b) ∧ ∀ n, y ∈ closure (U (PiNat.res x n)) := by
    by_cases m : x ∈ visits (a ⁻¹' b)
    · obtain ⟨y,p⟩ := cluster down cell m
      exact ⟨y,fun _ => p⟩
    exact ⟨u 0,fun q => (m q).elim⟩
  choose z hz using point
  have into : MapsTo z (visits (a ⁻¹' b)) (closure (u '' b)) := fun x hx => (hz x hx).1
  refine into.countable_of_injOn ?_ (small _ hb)
  intro x hx y hy eq
  have a := (hz x hx).2
  rw [eq] at a
  exact unique_path fork a (hz y hy).2

/-- Without an open-window restriction this is an ordinary reduction. -/
theorem reduction {J : SetIdeal ℕ} (dense : DenseRange u)
    (small : ∀ a : Set ℕ, J.Small (· ∈ a) → (closure (u '' a)).Countable)
    (h : Preperfect K) (ne : K.Nonempty) :
    Katetov J trace := by
  obtain ⟨a,_,ha⟩ := reduction_on dense small h isOpen_univ (by simpa using ne)
  exact ⟨a,ha⟩

end TraceWindow
end InfinitaryCombinatorics.Forcing.Sacks
