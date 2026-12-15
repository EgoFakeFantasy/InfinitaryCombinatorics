import InfinitaryCombinatorics.MAD.SplitterSeats

/-!
# The moving test attached to an initial history

A path records the **set selected**, rather than its bit. A test
depends only on earlier sets and on the tags at earlier matching
prefixes. The disjoint columns remove all earlier exits in the
same row, including the old carriers that ended at a prefix.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

abbrev Path := SIndex → Set ℕ

def Agree (D E : Path) (i : SIndex) : Prop := ∀ j < i, D j = E j

structure Tag where
  carrier : Set ℕ
  stop : SIndex
  path : Path

def Terminal (H : Set Tag) (D : Path) (i : SIndex) : Set ℕ :=
  {x | ∃ t ∈ H, t.stop = i ∧ Agree t.path D i ∧ x ∈ t.carrier}

/-- The part leaving the path, including a possible old tag there. -/
def exit (H : Set Tag) (D : Path) (i : SIndex) := (D i)ᶜ ∪ Terminal H D i

def slice (H : Set Tag) (D : Path) (u : ℕ → SIndex) (n : ℕ) :=
  exit H D (u n) \ ⋃ m < n, exit H D (u m)

theorem separate_slice (H : Set Tag) (D : Path) (u : ℕ → SIndex) :
    Separated (slice H D u) := by
  intro n m x p q
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim (q.2 (mem_iUnion₂.mpr ⟨n,h,p.1⟩))
  · exact h
  · exact False.elim (p.2 (mem_iUnion₂.mpr ⟨m,h,q.1⟩))

structure Scheme where
  U : SIndex → ℕ → SIndex
  meet : Meeting U
  P : Placement
  F : BIndex → ℕ → ℕ
  unb : Unbounded F
  S : SIndex → Set ℕ
  split : PositiveSplitters (range S)

theorem Scheme.exists_scheme (bs : boundingNumber < R0.splittingNumber)
    {U} (h : Meeting U) : Nonempty Scheme := by
  obtain ⟨P⟩ := exists_placement bs
  obtain ⟨F,u⟩ := tests_exist
  obtain ⟨S,w⟩ := positive_splitters
  exact ⟨⟨U,h,P,F,u,S,w⟩⟩

noncomputable section
variable (σ : Scheme) (H : Set Tag) (D : Path)

private def dispatch (q : SIndex × Option BIndex) : Set ℕ := by
  classical
  exact match q.2 with
    | none => σ.S q.1
    | some k => if Valid σ.U q.1 then band (slice H D (σ.U q.1)) (σ.F k) else ∅

def cut (i : SIndex) : Set ℕ := by
  classical
  exact if h : i ∈ range σ.P.seat then dispatch σ H D h.choose else ∅

private theorem cut_at (q) : cut σ H D (σ.P.seat q) = dispatch σ H D q := by
  have t : σ.P.seat q ∈ range σ.P.seat := mem_range_self _
  rw [cut,dif_pos t,σ.P.seat.injective t.choose_spec]

theorem cut_base (i) : cut σ H D (σ.P.seat (i,none)) = σ.S i := by
  rw [cut_at]
  rfl

theorem cut_test {i} (h : Valid σ.U i) (k) :
    cut σ H D (σ.P.seat (i,some k)) = band (slice H D (σ.U i)) (σ.F k) := by
  rw [cut_at]
  simp [dispatch,h]

/-- A change to the tags is immaterial if no new terminal set
appears at the proper prefixes of the path. -/
theorem cut_congr {G : Set Tag} {E : Path} {i} (a : Agree D E i)
    (b : ∀ j < i, Terminal H D j = Terminal G E j) :
    cut σ H D i = cut σ G E i := by
  classical
  have h (j) (l : j < i) : exit H D j = exit G E j := by rw [exit,exit,a j l,b j l]
  by_cases t : i ∈ range σ.P.seat
  · obtain ⟨⟨r,k⟩,rfl⟩ := t
    rw [cut_at,cut_at]
    cases k with
    | none => rfl
    | some k =>
      by_cases v : Valid σ.U r
      · have eq : slice H D (σ.U r) = slice G E (σ.U r) := by
          have w (n) := h (σ.U r n) ((v.2 n).trans (σ.P.later (r,some k)))
          funext n
          unfold slice
          rw [w]
          congr 1
          exact iUnion_congr fun m => iUnion_congr fun _ => w m
        simp [dispatch,v,eq]
      · simp [dispatch,v]
  · simp [cut,t]

theorem cut_exists {A : Set (Set ℕ)} (ha : ADFamily A)
    {X : Set ℕ} (hx : ¬ InIdeal A X) : ∃ i, PosSplit A X (cut σ H D i) := by
  obtain ⟨_,⟨i,rfl⟩,h⟩ := σ.split A ha X hx
  exact ⟨σ.P.seat (i,none),by rwa [cut_base]⟩

end
end InfinitaryCombinatorics.MADTheory.ShelahPlate
