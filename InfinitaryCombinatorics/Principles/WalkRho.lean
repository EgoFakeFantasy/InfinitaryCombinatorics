import InfinitaryCombinatorics.Principles.WalkSplice
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-! The positional word is ρ₀ for short rows. For finite cuts we can
work directly in ℕ. The largest entry ρ₁ gives the coherent finite-to-one
family used in Moore, A solution to the L space problem, §2. -/
namespace InfinitaryCombinatorics
open Set Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

theorem WalkSystem.word_splice {κ : Cardinal.{u}} (W : WalkSystem κ X)
    {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.rows.Stable i j z) :
    W.word i z = W.word j z ++ W.word i j := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rcases h.eq_or_lt with rfl | lt
    · have e : W.word j j = [] := by rw [WalkSystem.word]; simp
      rw [e,List.nil_append]
    unfold WalkRows.Stable at ok
    rw [W.rows.upper_cons lt] at ok
    have same : W.step (l.trans_lt lt) = W.step lt :=
      W.rows.step_stable l lt (ok _ List.mem_cons_self)
    have dig : W.digit (l.trans_lt lt) = W.digit lt := by
      apply typein_injective LT.lt
      rw [W.digit_rank,W.digit_rank,show W.pos (l.trans_lt lt) = W.pos lt from Subtype.ext same]
    conv_lhs => rw [WalkSystem.word,dite_eq_left (l.trans_lt lt),dig,same]
    conv_rhs => lhs; rw [WalkSystem.word,dite_eq_left lt]
    rw [List.cons_append,ih _ (W.step_lt lt) (W.step_mem lt).2
      (fun _ m => ok _ (List.mem_cons_of_mem _ m))]

namespace WalkRows
variable (W : WalkRows X) (fin : W.FiniteCuts)
noncomputable section

def rho0 (_ : W.FiniteCuts) (i z : X) : List ℕ :=
  (W.upper i z).map fun t => (W.C t ∩ Iio i).ncard

def rho1 (fin : W.FiniteCuts) (i z : X) : ℕ := (W.rho0 fin i z).foldr max 0

theorem rho0_splice {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.Stable i j z) :
    W.rho0 fin i z = W.rho0 fin j z ++ W.rho0 fin i j := by
  unfold rho0
  rw [W.upper_splice l h ok,List.map_append]
  congr 1
  apply List.map_congr_left
  intro t m
  rw [W.cut_stable l (ok _ m)]

theorem rho1_splice {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.Stable i j z) :
    W.rho1 fin i z = max (W.rho1 fin j z) (W.rho1 fin i j) := by
  rw [rho1,W.rho0_splice fin l h ok,rho1,rho1]
  induction W.rho0 fin j z with
  | nil => simp
  | cons a r ih => simp only [List.cons_append,List.foldr_cons,ih,max_assoc]

theorem rho1_cons {i z : X} (h : i < z) :
    W.rho1 fin i z = max (W.C z ∩ Iio i).ncard (W.rho1 fin i (W.step h)) := by
  simp only [rho1,rho0,W.upper_cons h,List.map_cons,List.foldr_cons]

omit [WellFoundedLT X] in
include fin in
theorem finite_digits (z : X) (n : ℕ) :
    {t ∈ W.C z | (W.C z ∩ Iio t).ncard ≤ n}.Finite := by
  let f (t : X) := (W.C z ∩ Iio t).ncard
  have mono : StrictMonoOn f (W.C z) := by
    intro a ha b hb lt
    refine Set.ncard_lt_ncard ⟨(fun _ h => ⟨h.1,lt_trans h.2 lt⟩),?_⟩
      (fin (W.below z hb))
    exact fun sub => lt_irrefl a (sub (show a ∈ W.C z ∩ Iio b from ⟨ha,lt⟩)).2
  exact Set.Finite.of_injOn (f := f) (fun _ h => h.2)
    (mono.injOn.mono (fun _ h => h.1)) (Set.finite_Iic n)

theorem rho1_sublevel (z : X) (n : ℕ) : {i | i < z ∧ W.rho1 fin i z ≤ n}.Finite := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    let F (t : X) := insert t {i | i < t ∧ W.rho1 fin i t ≤ n}
    have b := (W.finite_digits fin z n).biUnion (t := F)
      (fun t ht => (ih t (W.below z ht.1)).insert t)
    apply b.subset
    rintro i ⟨hi,le⟩
    rw [W.rho1_cons fin hi,max_le_iff] at le
    have m := W.step_mem hi
    have eq : W.C z ∩ Iio (W.step hi) = W.C z ∩ Iio i := by
      refine Set.Subset.antisymm (fun t ht => ⟨ht.1,lt_of_not_ge
        (fun l => (show t < W.step hi from ht.2).not_ge (W.step_le hi ht.1 l))⟩) ?_
      exact fun t ht => ⟨ht.1,lt_of_lt_of_le ht.2 m.2⟩
    refine mem_iUnion.mpr ⟨W.step hi,mem_iUnion.mpr ⟨⟨m.1,by rw [eq]; exact le.1⟩,?_⟩⟩
    exact (show i ≤ W.step hi from m.2).eq_or_lt.imp_right (fun lt => ⟨lt,le.2⟩)

theorem rho1_coherent (j z : X) (h : j ≤ z) :
    {i | i < j ∧ W.rho1 fin i z ≠ W.rho1 fin i j}.Finite := by
  induction j using WellFoundedLT.induction generalizing z with
  | ind j ih =>
    by_cases pos : ∃ b, b < j
    · let b := W.lambda j z
      have bj : b < j := (W.lambda_lt pos _ _).mpr (W.stable_of_finiteCuts fin pos _)
      have low := (ih b bj z (bj.le.trans h)).union (ih b bj j bj.le)
      apply ((low.insert b).union (W.rho1_sublevel fin j (W.rho1 fin j z))).subset
      rintro i ⟨ij,ne⟩
      rcases lt_trichotomy i b with ib | eq | bi
      · by_cases e : W.rho1 fin i z = W.rho1 fin i b
        · exact Or.inl (Or.inr (Or.inr ⟨ib,fun e' => ne (e.trans e'.symm)⟩))
        exact Or.inl (Or.inr (Or.inl ⟨ib,e⟩))
      · exact Or.inl (Or.inl eq)
      · refine Or.inr ⟨ij,le_of_not_gt fun lt => ne ?_⟩
        exact (W.rho1_splice fin ij.le h (W.stable_of_lambda bi)).trans (max_eq_right lt.le)
    · exact (Set.finite_empty).subset (fun i hi => (pos ⟨i,hi.1⟩).elim)

end
end WalkRows
end InfinitaryCombinatorics
