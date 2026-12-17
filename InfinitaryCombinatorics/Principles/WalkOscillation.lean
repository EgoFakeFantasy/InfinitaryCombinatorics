import InfinitaryCombinatorics.Principles.WalkRho

/-! Oscillations on the reduced lower trace. The comparison bit is true
at a strict excess. A crossing is a false bit followed by a true one.
The previous bit must be carried across a join, even for singleton traces. -/
namespace InfinitaryCombinatorics
open Set
universe u
variable {X : Type u}

namespace Oscillation

def scan (p : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if !p && b then 1 else 0) + scan b bs

def lastBit (p : Bool) : List Bool → Bool
  | [] => p
  | b :: bs => lastBit b bs

theorem scan_append (p : Bool) (a b : List Bool) :
    scan p (a ++ b) = scan p a + scan (lastBit p a) b := by
  induction a generalizing p with
  | nil => simp [scan,lastBit]
  | cons x xs ih => simp only [List.cons_append,scan,lastBit,ih,Nat.add_assoc]

theorem scan_le (p : Bool) (a : List Bool) : scan p a ≤ a.length := by
  induction a generalizing p with
  | nil => simp [scan]
  | cons x xs ih =>
    have := ih x
    rw [scan,List.length_cons]
    split <;> omega

def bits (f g : X → ℕ) (l : List X) : List Bool := l.map fun t => decide (g t < f t)

/-- Starting with true suppresses the spurious crossing before the first point. -/
def count (f g : X → ℕ) (l : List X) : ℕ := scan true (bits f g l)

theorem count_lt (f g : X → ℕ) {l : List X} (h : l ≠ []) :
    count f g l < l.length := by
  cases l with
  | nil => contradiction
  | cons t l =>
    simpa [count,bits,scan] using Nat.lt_succ_of_le (scan_le (decide (g t < f t)) (bits f g l))

theorem count_congr {f g f' g' : X → ℕ} {l : List X}
    (h : ∀ t ∈ l, g t < f t ↔ g' t < f' t) : count f g l = count f' g' l := by
  unfold count bits
  congr 1
  apply List.map_congr_left
  intro t m
  simp only [h t m]

theorem count_append (f g : X → ℕ) (a b : List X) :
    count f g (a ++ b) = count f g a + scan (lastBit true (bits f g a)) (bits f g b) := by
  simp only [count,bits,List.map_append,scan_append]

end Oscillation

namespace WalkRows
open Oscillation
variable [LinearOrder X] [WellFoundedLT X] (W : WalkRows X)
noncomputable section

omit [WellFoundedLT X] in
theorem records_append (a b : List X)
    (sep : ∀ x ∈ a, ∀ y ∈ records b, x < y) :
    records (a ++ b) = records a ++ records b := by
  induction a with
  | nil => simp [records]
  | cons x xs ih =>
    have all : (records b).filter (fun y => decide (x < y)) = records b :=
      List.filter_eq_self.mpr (fun y m => decide_eq_true (sep _ List.mem_cons_self y m))
    rw [List.cons_append,records,ih (fun _ h => sep _ (List.mem_cons_of_mem _ h)),
      List.filter_append,all,records,List.cons_append]

theorem lower_splice {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.Stable i j z)
    (sep : ∀ x ∈ W.lower j z, ∀ y ∈ W.lower i j, x < y) :
    W.lower i z = W.lower j z ++ W.lower i j := by
  unfold lower
  rw [W.full_splice l h ok]
  apply records_append
  intro t m y hy
  obtain ⟨x,hx,le⟩ := records_cover m
  exact le.trans_lt (sep _ hx y hy)

/-- Below a limit target the two lower traces eventually concatenate.
The cutoff is itself a row point strictly above λ. -/
theorem lower_eventually {j z : X} (lim : j ∈ PcfProject.StrictLimitPoints Set.univ)
    (h : j ≤ z) (ok : W.Stable j j z) :
    ∃ b < j, ∀ i, b < i → i < j → W.lower i z = W.lower j z ++ W.lower i j := by
  have lt := (W.lambda_lt lim.1 _ _).mpr ok
  obtain ⟨t,_,lt',tj⟩ := lim.2 _ lt
  obtain ⟨b,hb,tb⟩ := W.cofinal tj
  have lb := lt'.trans_le tb
  refine ⟨b,W.below j hb,fun i bi ij => W.lower_splice ij.le h
    (W.stable_of_lambda (lb.trans bi)) ?_⟩
  intro x hx y hy
  have xb := W.stable_of_lambda lb
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ((W.lower_sublist _ _).subset hx)
  have cut := (xb s hs).trans_le ((W.cutSup_isLUB i j).1 ⟨hb,bi⟩)
  rw [W.lower_cons ij] at hy
  rcases List.mem_cons.mp hy with rfl | m
  · exact cut
  exact cut.trans (of_decide_eq_true (List.mem_filter.mp m).2)

def osc (fin : W.FiniteCuts) (i z : X) : ℕ :=
  count (fun t => W.rho1 fin t i) (fun t => W.rho1 fin t z) (W.lower i z)

theorem osc_lt (fin : W.FiniteCuts) {i z : X} (h : i < z) : W.osc fin i z < W.rho2 i z := by
  have bd := (W.lower_sublist i z).length_le
  rw [fullLower,List.length_map] at bd
  exact (count_lt _ _ (W.lower_nonempty h)).trans_le bd

/-- Finite disagreement of columns gives actual agreement on all
sufficiently late lower traces, at the same time as the trace split. -/
theorem osc_stabilizes (fin : W.FiniteCuts) {j z : X}
    (lim : j ∈ PcfProject.StrictLimitPoints Set.univ) (h : j ≤ z) :
    ∃ b < j, ∀ i, b < i → i < j →
      W.lower i z = W.lower j z ++ W.lower i j ∧
      ∀ t ∈ W.lower i j, W.rho1 fin t z = W.rho1 fin t j := by
  obtain ⟨a,aj,join⟩ := W.lower_eventually lim h (W.stable_of_finiteCuts fin lim.1 z)
  obtain ⟨m,hm,top⟩ := ((W.rho1_coherent fin j z h).insert a).exists_maximal
    ⟨a,Or.inl rfl⟩
  have mj : m < j := by
    rcases hm with rfl | r
    · exact aj
    exact r.1
  have am := le_of_not_gt (fun ma => ma.not_ge (top (Or.inl rfl) ma.le))
  obtain ⟨y,_,my,yj⟩ := lim.2 _ mj
  obtain ⟨b,hb,yb⟩ := W.cofinal yj
  have mb := my.trans_le yb
  refine ⟨b,W.below j hb,fun i bi ij => ⟨join i (am.trans_lt (mb.trans bi)) ij,?_⟩⟩
  intro t ht
  have mt : m < t := by
    have cut := mb.trans_le ((W.cutSup_isLUB i j).1 ⟨hb,bi⟩)
    rw [W.lower_cons ij] at ht
    rcases List.mem_cons.mp ht with rfl | r
    · exact cut
    exact cut.trans (of_decide_eq_true (List.mem_filter.mp r).2)
  by_contra ne
  exact mt.not_ge (top (Or.inr ⟨(W.lower_le ht).trans_lt ij,ne⟩) mt.le)

/-- Above the finite set where the columns j and z differ, the new
part of the oscillation can be computed entirely with the j-column. -/
theorem osc_splice (fin : W.FiniteCuts) {i j z : X}
    (join : W.lower i z = W.lower j z ++ W.lower i j)
    (agree : ∀ t ∈ W.lower i j, W.rho1 fin t z = W.rho1 fin t j) :
    let f := fun t => W.rho1 fin t i
    let g := fun t => W.rho1 fin t z
    W.osc fin i z = count f g (W.lower j z) +
      scan (lastBit true (bits f g (W.lower j z))) (bits f (fun t => W.rho1 fin t j) (W.lower i j)) := by
  dsimp only [osc]
  rw [join,count_append]
  have e : bits (fun t => W.rho1 fin t i) (fun t => W.rho1 fin t z) (W.lower i j) =
      bits (fun t => W.rho1 fin t i) (fun t => W.rho1 fin t j) (W.lower i j) := by
    apply List.map_congr_left
    intro t ht
    simp only [agree t ht]
  rw [e]

end
end WalkRows
end InfinitaryCombinatorics
