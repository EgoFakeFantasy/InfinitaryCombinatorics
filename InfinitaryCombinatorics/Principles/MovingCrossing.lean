import InfinitaryCombinatorics.Principles.CrossingColors

/-!
# Moving one isolated point of a club

A first crossing can be lowered into the gap immediately preceding it.
The row stays closed, and every stationary test on successor positions
is unchanged, even when a different position is modified on each row.
-/

namespace InfinitaryCombinatorics
open Set Cardinal SetIdeal
universe u
variable {X K I : Type u}

/-- The two maps agree off at most one index. -/
def OneChange (f g : K → X) : Prop :=
  g = f ∨ ∃ k, ∀ l, l ≠ k → g l = f l

section Move
variable [LinearOrder X] [LinearOrder K] {δ a b x : X} {f : K → X}

theorem SetIdeal.FirstCrossing.isolated (h : FirstCrossing f δ a b)
    (row : ClubEnumeration δ f) (lt : a < b) :
    b ∈ range f ∧ b ∉ PcfProject.StrictLimitPoints (range f) ∧
      Disjoint (range f) (Ico a b) := by
  obtain ⟨_,_,k,eq,first⟩ := h
  have gap : Disjoint (range f) (Ico a b) := by
    apply disjoint_left.mpr
    rintro _ ⟨l,rfl⟩ ⟨lo,hi⟩
    exact (row.below l).not_ge (first l (row.strict.lt_iff_lt.mp (hi.trans_eq eq.symm)) lo)
  refine ⟨⟨k,eq⟩,?_,gap⟩
  intro acc
  obtain ⟨y,hy,l,u⟩ := acc.2 a lt
  exact disjoint_left.mp gap hy ⟨l.le,u⟩

theorem SetIdeal.FirstCrossing.move [NoMaxOrder K] (h : FirstCrossing f δ a b)
    (row : ClubEnumeration δ f) (ax : a < x) (xb : x < b) :
    ∃ g : K → X, ClubEnumeration δ g ∧ FirstCrossing g δ a x ∧ OneChange f g := by
  classical
  obtain ⟨_,bd,k,eq,first⟩ := h
  have before (i) (hi : i < k) : f i < a :=
    lt_of_not_ge fun ha => (row.below i).not_ge (first i hi ha)
  let g (j : K) := if j = k then x else f j
  have atK : g k = x := by simp [g]
  have off (l) (ne : l ≠ k) : g l = f l := by simp [g,ne]
  refine ⟨g,row.interlace ?_ ?_,⟨ax.le,xb.trans bd,k,atK,?_⟩,Or.inr ⟨k,off⟩⟩
  · intro i
    by_cases e : i = k
    · rw [e,atK,eq]
      exact xb.le
    exact (off i e).le
  · intro i j lt
    by_cases e : j = k
    · rw [e,atK]
      exact (before i (lt.trans_eq e)).trans ax
    rw [off j e]
    exact row.strict lt
  intro l hl ge
  rw [off l hl.ne] at ge
  exact ((before l hl).not_ge ge).elim

end Move

variable [LinearOrder K] [WellFoundedLT K] [SuccOrder K] [NoMaxOrder K]

theorem OneChange.stationary_iff {f g : K → X} (h : OneChange f g)
    (hk : Order.cof K ≠ ℵ₀) (P : K → X → Prop) :
    Stationary {j | P j (g (Order.succ j))} ↔ Stationary {j | P j (f (Order.succ j))} := by
  rcases h with eq | ⟨k,off⟩
  · rw [eq]
  have tail {j : K} (hj : j ∈ Ici k) : g (Order.succ j) = f (Order.succ j) :=
    off _ ((mem_Ici.mp hj).trans_lt (Order.lt_succ j)).ne'
  constructor
  · intro stat
    apply (stat.inter_club (PcfProject.isClub_Ici k) hk).mono
    rintro j ⟨m,hj⟩
    change P j (g (Order.succ j)) at m
    rwa [tail hj] at m
  intro stat
  apply (stat.inter_club (PcfProject.isClub_Ici k) hk).mono
  rintro j ⟨m,hj⟩
  change P j (g (Order.succ j))
  rw [tail hj]
  exact m

theorem OneChange.colored_iff {f g : K → X} (h : OneChange f g)
    (hk : Order.cof K ≠ ℵ₀) (c : K → I) (E : Set X) :
    ColoredSuccessorHits g c E ↔ ColoredSuccessorHits f c E :=
  forall_congr' fun i => h.stationary_iff hk (fun j x => x ∈ E ∧ c j = i)

variable [LinearOrder X] {S : Set X} {f g : X → K → X}

theorem GuessesSuccessors.of_one_change (guess : GuessesSuccessors S f)
    (hk : Order.cof K ≠ ℵ₀) (rows : ∀ δ, ClubEnumeration δ (f δ) → ClubEnumeration δ (g δ))
    (same : ∀ δ, OneChange (f δ) (g δ)) : GuessesSuccessors S g := by
  refine ⟨fun δ hδ => rows δ (guess.rows δ hδ),fun E hE => ?_⟩
  apply (guess.guesses E hE).mono
  exact fun δ m => ⟨m.1,((same δ).stationary_iff hk (fun _ x => x ∈ E)).mpr m.2⟩

variable [WellFoundedLT X]

theorem successorGuessIdeal.of_one_change (hc : Order.cof X ≠ ℵ₀)
    (hk : Order.cof K ≠ ℵ₀) (same : ∀ δ, OneChange (f δ) (g δ)) (U : Set X) :
    successorGuessIdeal hc U g = successorGuessIdeal hc U f := by
  apply PcfProject.Ideal.ext
  intro A
  constructor
  · rintro ⟨E,hE,fail⟩
    exact ⟨E,hE,fun δ m h => fail δ m
      (((same δ).stationary_iff hk (fun _ x => x ∈ E)).mpr h)⟩
  rintro ⟨E,hE,fail⟩
  exact ⟨E,hE,fun δ m h => fail δ m
    (((same δ).stationary_iff hk (fun _ x => x ∈ E)).mp h)⟩

theorem coloredGuessIdeal.of_one_change (hc : Order.cof X ≠ ℵ₀)
    (hk : Order.cof K ≠ ℵ₀) (same : ∀ δ, OneChange (f δ) (g δ)) (U : Set X) (c : K → I) :
    coloredGuessIdeal hc U g c = coloredGuessIdeal hc U f c := by
  apply PcfProject.Ideal.ext
  intro A
  constructor
  · rintro ⟨E,hE,fail⟩
    exact ⟨E,hE,fun δ m h => fail δ m (((same δ).colored_iff hk c E).mpr h)⟩
  rintro ⟨E,hE,fail⟩
  exact ⟨E,hE,fun δ m h => fail δ m (((same δ).colored_iff hk c E).mp h)⟩

end InfinitaryCombinatorics
