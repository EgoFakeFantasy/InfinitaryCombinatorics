import InfinitaryCombinatorics.Principles.WalkTraces

/-! Stabilizing a walk below an intermediate target. The bound uses all cut
suprema, including the last one. At a limit cut the strict bound can fail. -/
namespace InfinitaryCombinatorics.WalkRows
open Set
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] (W : WalkRows X)
noncomputable section

def rho2 (i z : X) := (W.upper i z).length

/-- λₖ is the largest of the first k cut suprema. Use the least point
for the empty prefix and truncate k at the length of the walk. -/
def lambdaPrefix (i z : X) (k : ℕ) : X :=
  ((W.fullLower i z).take k).foldr max (wellFounded_lt.min univ ⟨i,mem_univ _⟩)

def lambda (i z : X) : X := W.lambdaPrefix i z (W.rho2 i z)

def Stable (i j z : X) : Prop := ∀ t ∈ W.upper j z, W.cutSup j t < i

omit [WellFoundedLT X] in
private theorem fold_lt {a b : X} (l : List X) (h : b < a) :
    l.foldr max b < a ↔ ∀ t ∈ l, t < a := by
  induction l with
  | nil => simp [h]
  | cons x xs ih => simp [max_lt_iff,ih]

theorem lambdaPrefix_lt {a : X} (pos : ∃ b, b < a) (i z : X) (k : ℕ) :
    W.lambdaPrefix i z k < a ↔ ∀ t ∈ (W.fullLower i z).take k, t < a := by
  obtain ⟨b,h⟩ := pos
  exact fold_lt _ ((WellFoundedLT.min_le (mem_univ b)).trans_lt h)

theorem lambda_lt {a : X} (pos : ∃ b, b < a) (i z : X) :
    W.lambda i z < a ↔ W.Stable a i z := by
  rw [lambda,W.lambdaPrefix_lt pos]
  have e : W.rho2 i z = (W.fullLower i z).length := by simp [rho2,fullLower]
  rw [e,List.take_length]
  simp [Stable,fullLower]

theorem lambda_le (i z : X) : W.lambda i z ≤ i := by
  by_contra! lt
  exact lt_irrefl _ ((W.lambda_lt ⟨i,lt⟩ i z).mpr
    (fun t _ => (W.cutSup_le i t).trans_lt lt))

theorem stable_of_lambda {i j z : X} (h : W.lambda j z < i) : W.Stable i j z :=
  (W.lambda_lt ⟨_,h⟩ j z).mp h

theorem step_stable {i j z : X} (l : i ≤ j) (h : j < z) (cut : W.cutSup j z < i) :
    W.step (l.trans_lt h) = W.step h := by
  refine le_antisymm (W.step_mono l h) (W.step_le h (W.step_mem _).1 ?_)
  by_contra! lt
  exact cut.not_ge ((show i ≤ W.step (l.trans_lt h) from (W.step_mem _).2).trans
    ((W.cutSup_isLUB j z).1 ⟨(W.step_mem _).1,lt⟩))

theorem cut_stable {i j z : X} (l : i ≤ j) (cut : W.cutSup j z < i) :
    W.C z ∩ Iio i = W.C z ∩ Iio j := by
  refine Set.Subset.antisymm (fun _ m => ⟨m.1,(show _ < i from m.2).trans_le l⟩) ?_
  exact fun _ m => ⟨m.1,((W.cutSup_isLUB _ _).1 m).trans_lt cut⟩

theorem upper_splice {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.Stable i j z) :
    W.upper i z = W.upper j z ++ W.upper i j := by
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    rcases h.eq_or_lt with rfl | lt
    · simp [W.upper_nil le_rfl]
    unfold Stable at ok
    rw [W.upper_cons lt] at ok
    rw [W.upper_cons (l.trans_lt lt),W.step_stable l lt (ok _ List.mem_cons_self),
      W.upper_cons lt,List.cons_append,ih _ (W.step_lt lt) (W.step_mem lt).2
        (fun _ m => ok _ (List.mem_cons_of_mem _ m))]

theorem rho2_splice {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.Stable i j z) :
    W.rho2 i z = W.rho2 j z + W.rho2 i j := by
  simp only [rho2,W.upper_splice l h ok,List.length_append]

theorem full_splice {i j z : X} (l : i ≤ j) (h : j ≤ z) (ok : W.Stable i j z) :
    W.fullLower i z = W.fullLower j z ++ W.fullLower i j := by
  unfold fullLower
  rw [W.upper_splice l h ok,List.map_append]
  congr 1
  apply List.map_congr_left
  intro t m
  have a := W.cutSup_isLUB i t
  rw [W.cut_stable l (ok t m)] at a
  exact a.unique (W.cutSup_isLUB _ _)

theorem stable_of_finiteCuts (fin : W.FiniteCuts) {j : X} (pos : ∃ b, b < j) (z : X) :
    W.Stable j j z := by
  intro t m
  exact lt_of_le_of_ne (W.cutSup_le j t) (fun e =>
    no_acc_of_finite_cut (fin (W.upper_bounds m).1) ((W.cutSup_eq_target pos t).mp e))

end
end InfinitaryCombinatorics.WalkRows
