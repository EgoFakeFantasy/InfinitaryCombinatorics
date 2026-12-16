import InfinitaryCombinatorics.Principles.MinimalWalk
import InfinitaryCombinatorics.Principles.LadderWalks

/-! Full and reduced lower traces. Following the lower-trace recursion
in Moore, *A solution to the L space problem*, §2, keep successive
record highs, discarding duplicates. For general club sequences use
least upper bounds. At an accumulation cut the bound can be the target.
On ω-ladders nonempty cuts have actual maxima. -/
namespace InfinitaryCombinatorics.WalkRows
open Set
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] (W : WalkRows X)
noncomputable section

/-- The empty cut gives the minimum of the ambient order. -/
def cutSup (i z : X) : X :=
  wellFounded_lt.min (upperBounds (W.C z ∩ Iio i))
    ⟨i,fun _ m => (show _ < i from m.2).le⟩

theorem cutSup_isLUB (i z : X) : IsLUB (W.C z ∩ Iio i) (W.cutSup i z) :=
  ⟨wellFounded_lt.min_mem _ _,fun _ m => WellFoundedLT.min_le m⟩

theorem cutSup_le (i z : X) : W.cutSup i z ≤ i :=
  (W.cutSup_isLUB i z).2 (fun _ m => (show _ < i from m.2).le)

theorem cutSup_empty {i z : X} (e : W.C z ∩ Iio i = ∅) (x : X) : W.cutSup i z ≤ x :=
  (W.cutSup_isLUB i z).2 (by simp [e])

theorem cutSup_max {i z : X} (f : (W.C z ∩ Iio i).Finite)
    (ne : (W.C z ∩ Iio i).Nonempty) : IsGreatest (W.C z ∩ Iio i) (W.cutSup i z) := by
  obtain ⟨m,hm,maximal⟩ := f.exists_maximal ne
  have b : m ∈ upperBounds (W.C z ∩ Iio i) :=
    fun _ h => le_of_not_gt fun l => l.not_ge (maximal h l.le)
  have e := le_antisymm ((W.cutSup_isLUB i z).2 b) ((W.cutSup_isLUB i z).1 hm)
  exact ⟨e.symm ▸ hm,(W.cutSup_isLUB i z).1⟩

theorem cutSup_eq_target {i : X} (pos : ∃ a, a < i) (z : X) :
    W.cutSup i z = i ↔ i ∈ PcfProject.StrictLimitPoints (W.C z) := by
  constructor
  · intro e
    refine ⟨pos,fun a ha => ?_⟩
    by_contra no
    apply ha.not_ge
    exact e.ge.trans ((W.cutSup_isLUB i z).2 fun t ht =>
      le_of_not_gt fun l => no ⟨t,ht.1,l,ht.2⟩)
  intro h
  refine le_antisymm (W.cutSup_le i z) (le_of_not_gt fun l => ?_)
  obtain ⟨t,m,lt,ti⟩ := h.2 _ l
  exact lt.not_ge ((W.cutSup_isLUB i z).1 ⟨m,ti⟩)

/-- Cut suprema in order of traversal, with repetitions. -/
def fullLower (i z : X) := (W.upper i z).map (W.cutSup i)

def records : List X → List X
  | [] => []
  | a :: l => a :: (records l).filter (fun b => decide (a < b))

def lower (i z : X) := records (W.fullLower i z)

theorem lower_cons {i z : X} (h : i < z) :
    W.lower i z = W.cutSup i z :: (W.lower i (W.step h)).filter
      (fun b => decide (W.cutSup i z < b)) := by
  simp only [lower,fullLower,W.upper_cons h,List.map_cons,records]

@[simp] theorem lower_self (i : X) : W.lower i i = [] := by
  simp [lower,fullLower,W.upper_nil le_rfl,records]

theorem lower_nonempty {i z : X} (h : i < z) : W.lower i z ≠ [] := by
  rw [W.lower_cons h]
  exact List.cons_ne_nil _ _

omit [WellFoundedLT X] in
theorem records_sublist (l : List X) : (records l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons a l ih => exact .cons_cons a ((List.filter_sublist).trans ih)

omit [WellFoundedLT X] in
theorem records_increasing (l : List X) : (records l).Pairwise (· < ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [records,List.pairwise_cons]
    exact ⟨fun _ m => of_decide_eq_true (List.mem_filter.mp m).2,ih.sublist List.filter_sublist⟩

omit [WellFoundedLT X] in
theorem records_cover {l : List X} {x : X} (m : x ∈ l) :
    ∃ y ∈ records l, x ≤ y := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rw [records]
    rcases List.mem_cons.mp m with rfl | h
    · exact ⟨_,List.mem_cons_self,le_rfl⟩
    obtain ⟨y,hy,le⟩ := ih h
    rcases lt_or_ge a y with lt | ge
    · exact ⟨y,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy,decide_eq_true lt⟩),le⟩
    exact ⟨_,List.mem_cons_self,le.trans ge⟩

omit [WellFoundedLT X] in
/-- Each retained value occurs at its first strict record, and conversely. -/
theorem mem_records {x : X} {l : List X} :
    x ∈ records l ↔ ∃ a b : List X, l = a ++ x :: b ∧ ∀ y ∈ a, y < x := by
  induction l with
  | nil =>
    constructor
    · simp [records]
    rintro ⟨a,b,e,_⟩
    simp at e
  | cons z l ih =>
    rw [records,List.mem_cons,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨h,lt⟩)
      · exact ⟨[],l,rfl,by simp⟩
      obtain ⟨a,b,rfl,p⟩ := ih.mp h
      exact ⟨z :: a,b,rfl,by simpa [lt] using p⟩
    rintro ⟨a,b,e,p⟩
    cases a with
    | nil => exact Or.inl (List.cons.inj e).1.symm
    | cons y a =>
      obtain ⟨rfl,t⟩ := List.cons.inj e
      exact Or.inr ⟨ih.mpr ⟨a,b,t,fun _ m => p _ (List.mem_cons_of_mem _ m)⟩,
        p _ List.mem_cons_self⟩

theorem lower_increasing (i z : X) : (W.lower i z).Pairwise (· < ·) :=
  records_increasing _

theorem lower_sublist (i z : X) : (W.lower i z).Sublist (W.fullLower i z) :=
  records_sublist _

theorem lower_le {i z x : X} (m : x ∈ W.lower i z) : x ≤ i := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ((W.lower_sublist i z).subset m)
  exact W.cutSup_le _ _

theorem target_mem_lower {i z : X} (pos : ∃ a, a < i) :
    i ∈ W.lower i z ↔ ∃ a ∈ W.upper i z, i ∈ PcfProject.StrictLimitPoints (W.C a) := by
  constructor
  · intro m
    obtain ⟨a,ha,e⟩ := List.mem_map.mp ((W.lower_sublist i z).subset m)
    exact ⟨a,ha,(W.cutSup_eq_target pos a).mp e⟩
  rintro ⟨a,ha,acc⟩
  have m : i ∈ W.fullLower i z := List.mem_map.mpr ⟨a,ha,(W.cutSup_eq_target pos a).mpr acc⟩
  obtain ⟨y,hy,l⟩ := records_cover m
  have e : y = i := le_antisymm (W.lower_le (i := i) (z := z) hy) l
  subst y
  exact hy

theorem lower_lt_of_finiteCuts (fin : W.FiniteCuts) {i z x : X}
    (pos : ∃ a, a < i) (m : x ∈ W.lower i z) : x < i := by
  refine lt_of_le_of_ne (W.lower_le m) fun e => ?_
  subst x
  obtain ⟨a,ha,acc⟩ := (W.target_mem_lower pos).mp m
  exact no_acc_of_finite_cut (fin (W.upper_bounds ha).1) acc

end
end InfinitaryCombinatorics.WalkRows
