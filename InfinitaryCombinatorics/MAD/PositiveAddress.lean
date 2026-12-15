import InfinitaryCombinatorics.MAD.MovingTests
import InfinitaryCombinatorics.MAD.SplitBranch

/-!
# Reading a positive set through the moving tests

A candidate positive set determines a preferred path. Its first
positive split is monotone under almost inclusion; taking a side
of that split forces the bit for any later positive refinement.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

noncomputable section
variable (σ : Scheme) (H : Set Tag) {A : Set (Set ℕ)}

def pick (A : Set (Set ℕ)) (X C : Set ℕ) : Set ℕ := by
  classical
  exact if InIdeal A (X \ C) then C else Cᶜ

theorem pick_cases (A : Set (Set ℕ)) (X C : Set ℕ) :
    pick A X C = C ∨ pick A X C = Cᶜ := by unfold pick; split <;> simp

theorem pick_small {X C : Set ℕ} (h : ¬ PosSplit A X C) :
    InIdeal A (X \ pick A X C) := by
  unfold pick
  split
  · assumption
  · rename_i w
    rw [sdiff_compl]
    exact not_not.mp fun e => h ⟨e,w⟩

theorem pick_unique {X C Y : Set ℕ} (hx : ¬ InIdeal A X)
    (hy : Y = C ∨ Y = Cᶜ) (s : InIdeal A (X \ Y)) :
    pick A X C = Y ∧ ¬ PosSplit A X C := by
  rcases hy with rfl | rfl
  · exact ⟨by simp [pick,s],fun p => p.2 s⟩
  · rw [sdiff_compl] at s
    have q : ¬ InIdeal A (X \ C) := by
      intro w
      apply hx
      exact (s.union w).mono fun x e =>
        or_iff_not_imp_right.mpr fun n => ⟨e,not_not.mp fun z => n ⟨e,z⟩⟩
    exact ⟨by simp [pick,q],fun p => p.1 s⟩

private def back (i : SIndex) (f : ∀ j : SIndex, j < i → Set ℕ) : Path :=
  fun j => if h : j < i then f j h else ∅

def address (A : Set (Set ℕ)) (X : Set ℕ) : Path :=
  wellFounded_lt.fix (C := fun _ => Set ℕ)
    fun i f => pick A X (cut σ H (back i f) i)

theorem same_cut {D E : Path} {i} (h : Agree D E i) : cut σ H D i = cut σ H E i := by
  apply cut_congr σ H D h
  intro j l
  ext x
  exact ⟨fun ⟨t,m,e,u,z⟩ => ⟨t,m,e,fun k r => (u k r).trans (h k (r.trans l)),z⟩,
         fun ⟨t,m,e,u,z⟩ => ⟨t,m,e,fun k r => (u k r).trans (h k (r.trans l)).symm,z⟩⟩

theorem address_at (A : Set (Set ℕ)) (X : Set ℕ) (i : SIndex) :
    address σ H A X i = pick A X (cut σ H (address σ H A X) i) := by
  have eq : address σ H A X i =
      pick A X (cut σ H (back i (fun j _ => address σ H A X j)) i) :=
    WellFounded.fix_eq _ _ _
  rw [eq]
  exact congrArg (pick A X) (same_cut σ H (fun _ l => by simp [back,l]))

variable (ha : ADFamily A) {X Y : Set ℕ}

def stop (ha : ADFamily A) (hx : ¬ InIdeal A X) : SIndex :=
  wellFounded_lt.min {i | PosSplit A X (cut σ H (address σ H A X) i)}
    (cut_exists σ H _ ha hx)

theorem stop_positive (hx : ¬ InIdeal A X) :
    PosSplit A X (cut σ H (address σ H A X) (stop σ H ha hx)) :=
  wellFounded_lt.min_mem {i | PosSplit A X (cut σ H (address σ H A X) i)}
    (cut_exists σ H _ ha hx)

theorem early_small (hx : ¬ InIdeal A X) {i} (l : i < stop σ H ha hx) :
    InIdeal A (X \ address σ H A X i) := by
  rw [address_at σ H A X i]
  exact pick_small fun e => l.not_ge (wellFounded_lt.min_le
    (s := {j | PosSplit A X (cut σ H (address σ H A X) j)}) (x := i) e)

private theorem transfer {C : Set ℕ} (sub : AlmostSubset Y X) (h : InIdeal A (X \ C)) :
    InIdeal A (Y \ C) := by
  apply ((inIdeal_of_finite A sub).union h).mono
  exact fun _ e => or_iff_not_imp_right.mpr fun n => ⟨e.1,fun t => n ⟨t,e.2⟩⟩

theorem address_mono (hx : ¬ InIdeal A X) (hy : ¬ InIdeal A Y) (sub : AlmostSubset Y X) :
    Agree (address σ H A Y) (address σ H A X) (stop σ H ha hx) ∧
      stop σ H ha hx ≤ stop σ H ha hy := by
  have get (i) (l : i < stop σ H ha hx) :
      address σ H A Y i = address σ H A X i ∧
      ¬ PosSplit A Y (cut σ H (address σ H A Y) i) := by
    have wf : WellFounded ((· < ·) : SIndex → SIndex → Prop) := wellFounded_lt
    induction i using wf.induction with
    | ind i ih =>
      have e := same_cut σ H (D := address σ H A Y) (E := address σ H A X)
        (i := i) fun j u => (ih j u (u.trans l)).1
      have s := transfer sub (early_small σ H ha hx l)
      have old : address σ H A X i = cut σ H (address σ H A X) i ∨
          address σ H A X i = (cut σ H (address σ H A X) i)ᶜ := by
        rw [address_at σ H A X i]
        exact pick_cases _ _ _
      rw [address_at σ H A Y i,e]
      exact pick_unique hy old s
  exact ⟨fun _ l => (get _ l).1,le_of_not_gt fun l =>
    (get _ l).2 (stop_positive σ H ha hy)⟩

def fork (ha : ADFamily A) (hx : ¬ InIdeal A X) (w : Bool) :=
  X ∩ side (cut σ H (address σ H A X) (stop σ H ha hx)) w

theorem fork_pos (hx : ¬ InIdeal A X) (w : Bool) :
    ¬ InIdeal A (fork σ H ha hx w) := by
  cases w with
  | false => exact (stop_positive σ H ha hx).2
  | true => exact (stop_positive σ H ha hx).1

theorem fork_code (hx : ¬ InIdeal A X) (hy : ¬ InIdeal A Y) (w : Bool)
    (sub : AlmostSubset Y (fork σ H ha hx w)) :
    stop σ H ha hx < stop σ H ha hy ∧
    address σ H A Y (stop σ H ha hx) =
      side (cut σ H (address σ H A X) (stop σ H ha hx)) w := by
  have eq := address_mono σ H ha hx hy (sub.trans (almostSubset_of_subset inter_subset_left))
  have c := same_cut σ H eq.1
  let M := cut σ H (address σ H A X) (stop σ H ha hx)
  have u : side M w = M ∨ side M w = Mᶜ := by cases w <;> simp [side]
  have v := pick_unique hy u
    (inIdeal_of_finite A (sub.trans (almostSubset_of_subset inter_subset_right)))
  refine ⟨eq.2.lt_of_ne ?_,?_⟩
  · intro e
    apply v.2
    have q := stop_positive σ H ha hy
    rw [← e,c] at q
    exact q
  · rw [address_at σ H A Y _,c]
    exact v.1

end
end InfinitaryCombinatorics.MADTheory.ShelahPlate
