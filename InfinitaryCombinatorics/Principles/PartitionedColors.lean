import InfinitaryCombinatorics.Principles.ColoredSuccessorGuessing
import InfinitaryCombinatorics.Principles.PartitionedSuccessorGuessing

/-!
# Simultaneous colored successor hits on disjoint sets of rows

For each prescribed cell there is a fixed coloring of the successor
indices. The row enumeration and row coloring are single functions
on the ambient order, chosen before the target club. The cells need
not exhaust that order.
-/
namespace InfinitaryCombinatorics
open Set Cardinal PCF Ordinal SetIdeal
universe u

private theorem glue_cells {X A B : Type u} {p : A → Set X}
    (hd : Pairwise fun i j => Disjoint (p i) (p j)) (r : A → X → B) (d : X → B) :
    ∃ g : X → B, ∀ i, ∀ x ∈ p i, g x = r i x := by
  classical
  refine ⟨fun x => if h : ∃ i, x ∈ p i then r h.choose x else d x,?_⟩
  intro i x hx
  have hit : ∃ j, x ∈ p j := ⟨i,hx⟩
  have eq : hit.choose = i := by
    by_contra ne
    exact disjoint_left.mp (hd ne) hit.choose_spec hx
  simp only [dite_eq_left hit,eq]

variable {X K A I : Type u} [LinearOrder X] [LinearOrder K] [SuccOrder K]
  {ν τ : Cardinal.{u}}

/-- The color function is constant as a function of the row on each
cell. Each color occurs stationarily often on each successful row. -/
structure ColoredSuccessorCells (p : A → Set X) (f : X → K → X) (c : X → K → I) : Prop where
  guesses : ∀ a, GuessesSuccessors (p a) f
  constant_on_cell : ∀ a, ∃ d : K → I, ∀ δ ∈ p a, c δ = d
  hits : ∀ E, IsClub E → ∀ a, Stationary {δ ∈ p a | ColoredSuccessorHits (f δ) (c δ) E}

/-- Positivity holds even in the guessing ideal for a larger domain. -/
theorem ColoredSuccessorCells.positive [WellFoundedLT X] [Nonempty I]
    {p : A → Set X} {f : X → K → X} {c : X → K → I} (h : ColoredSuccessorCells p f c)
    (hc : Order.cof X ≠ ℵ₀) {S : Set X} (a : A) (sub : p a ⊆ S)
    {E : Set X} (hE : IsClub E) :
    Positive (successorGuessIdeal hc S f) {δ ∈ p a | ColoredSuccessorHits (f δ) (c δ) E} := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply (clubTestIdeal.positive_iff_hits hc (successorRow_mono f)).mpr
  intro D hD
  obtain ⟨δ,⟨mem,hit⟩,_⟩ := h.hits _ (hE.inter hc hD) a D hD
  exact ⟨δ,⟨sub mem,mem,fun j => (hit j).mono fun _ t => ⟨t.1.1,t.2⟩⟩,
    (hit i).mono fun _ t => t.1.2⟩

/-- Preserve an existing enumeration that guesses on each cell. -/
theorem color_disjoint_successor_rows [WellFoundedLT X] (hν : ℵ₀ ≤ ν)
    {p : A → Set X} (hd : Pairwise fun i j => Disjoint (p i) (p j))
    {f : X → Point (Order.succ ν) → X} (cells : ∀ a, GuessesSuccessors (p a) f)
    (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν)
    (small : (Order.succ ν) ^ #I < Order.cof X) :
    ∃ c : X → Point (Order.succ ν) → I, ColoredSuccessorCells p f c := by
  have one : 1 ≤ #I := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr inferInstance)
  have gap := (self_le_power (Order.succ ν) one).trans_lt small
  have hc := ((hν.trans_lt (Order.lt_succ ν)).trans gap).ne'
  choose d ok using fun a => (cells a).successor_colors hν hc I hi small
  obtain ⟨c,eq⟩ := glue_cells hd (fun a _ => d a) (fun _ _ => Classical.choice ‹Nonempty I›)
  refine ⟨c,⟨cells,fun a => ⟨d a,eq a⟩,?_⟩⟩
  intro E hE a
  apply ((ok a E hE).2).mono
  rintro δ ⟨mem,hit⟩
  exact ⟨mem,by rwa [eq a δ mem]⟩

/-- A prescribed disjoint family can have any index type in the
ambient universe. No covering or nonemptiness of the family is needed. -/
theorem shelah_disjoint_colored_successor_guessing (hν : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν) (small : (Order.succ ν) ^ #I < τ)
    {p : A → Set (Point τ)} (hd : Pairwise fun i j => Disjoint (p i) (p j))
    (hs : ∀ a, Stationary (p a))
    (hS : ∀ a, p a ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ)
      (c : Point τ → Point (Order.succ ν) → I), ColoredSuccessorCells p f c := by
  choose g d guess hit using fun a =>
    shelah_colored_successor_guessing hν ht I hi small (hs a) (hS a)
  obtain ⟨f,ef⟩ := glue_cells hd g (fun δ _ => δ)
  obtain ⟨c,ec⟩ := glue_cells hd (fun a _ => d a) (fun _ _ => Classical.choice ‹Nonempty I›)
  refine ⟨f,c,⟨?_,fun a => ⟨d a,ec a⟩,?_⟩⟩
  · intro a
    refine ⟨fun δ m => ?_,fun E hE => ?_⟩
    · rw [ef a δ m]
      exact (guess a).rows δ m
    apply ((guess a).guesses E hE).mono
    rintro δ ⟨m,h⟩
    exact ⟨m,by rwa [ef a δ m]⟩
  intro E hE a
  apply (hit a E hE).mono
  rintro δ ⟨m,h⟩
  refine ⟨m,?_⟩
  rw [ef a δ m,ec a δ m]
  exact h

/-- Use the original stationary partition and its common sequence.
The same row coloring works simultaneously in all cells for every club. -/
theorem shelah_partitioned_successor_colors (hν : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (I : Type u) [Nonempty I] (hi : #I ≤ Order.succ ν) (small : (Order.succ ν) ^ #I < τ)
    {S : Set (Point τ)} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (p : Point τ → Set (Point τ)) (f : Point τ → Point (Order.succ ν) → Point τ)
      (c : Point τ → Point (Order.succ ν) → I),
      StationaryPartition S p ∧ GuessesSuccessors S f ∧ ColoredSuccessorCells p f c := by
  have one : 1 ≤ #I := Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr inferInstance)
  have gap := (self_le_power (Order.succ ν) one).trans_lt small
  have cf : Order.cof (Point τ) = τ := (cof_toType _).trans ht.cof_ord
  obtain ⟨p,f,hp,guess,cells⟩ := shelah_partitioned_successor_guessing
    (isRegular_succ hν) (hν.trans_lt (Order.lt_succ ν)) ht gap hs hS
  obtain ⟨c,hc⟩ := color_disjoint_successor_rows hν hp.2.1 cells I hi (small.trans_eq cf.symm)
  exact ⟨p,f,c,hp,guess,hc⟩

private theorem finite_color_bound {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (I : Type u) [Finite I] : #I ≤ κ ∧ κ ^ #I ≤ κ := by
  let _ := Fintype.ofFinite I
  refine ⟨(mk_lt_aleph0_iff.mpr inferInstance).le.trans hk,?_⟩
  rw [mk_fintype,power_natCast]
  exact Cardinal.power_nat_le hk

/-- Finite colors on prescribed cells, including at τ = (ν⁺)⁺. -/
theorem shelah_disjoint_finite_successor_colors (hν : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (lt : Order.succ ν < τ) (I : Type u) [Finite I] [Nonempty I]
    {p : A → Set (Point τ)} (hd : Pairwise fun i j => Disjoint (p i) (p j))
    (hs : ∀ a, Stationary (p a))
    (hS : ∀ a, p a ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ)
      (c : Point τ → Point (Order.succ ν) → I), ColoredSuccessorCells p f c := by
  obtain ⟨hi,pow⟩ := finite_color_bound (hν.trans (Order.lt_succ ν).le) I
  exact shelah_disjoint_colored_successor_guessing hν ht I hi (pow.trans_lt lt) hd hs hS

/-- Any nonempty finite color type in the ambient universe works. -/
theorem shelah_partitioned_finite_successor_colors (hν : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (lt : Order.succ ν < τ) (I : Type u) [Finite I] [Nonempty I]
    {S : Set (Point τ)} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (p : Point τ → Set (Point τ)) (f : Point τ → Point (Order.succ ν) → Point τ)
      (c : Point τ → Point (Order.succ ν) → I),
      StationaryPartition S p ∧ GuessesSuccessors S f ∧ ColoredSuccessorCells p f c := by
  obtain ⟨hi,pow⟩ := finite_color_bound (hν.trans (Order.lt_succ ν).le) I
  exact shelah_partitioned_successor_colors hν ht I hi (pow.trans_lt lt) hs hS

/-- An explicit n-color instance on one stationary domain. Only the
color type is lifted in the proof, so the conclusion uses Fin n for
arbitrary universe level of the ordinals. -/
theorem shelah_finite_successor_colors (hν : ℵ₀ ≤ ν) (ht : τ.IsRegular)
    (lt : Order.succ ν < τ) (n : ℕ) (hn : 1 ≤ n)
    {S : Set (Point τ)} (hs : Stationary S)
    (hS : S ⊆ CofinalityPoints (Point τ) (Order.succ ν)) :
    ∃ (f : Point τ → Point (Order.succ ν) → Point τ) (c : Point (Order.succ ν) → Fin n),
      GuessesSuccessors S f ∧ ∀ E, IsClub E →
        Stationary {δ ∈ S | ∀ i, Stationary {j | f δ (Order.succ j) ∈ E ∧ c j = i}} := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨hi,pow⟩ := finite_color_bound (hν.trans (Order.lt_succ ν).le) (ULift.{u} (Fin n))
  obtain ⟨f,c,guess,hit⟩ := shelah_colored_successor_guessing hν ht
    (ULift.{u} (Fin n)) hi (pow.trans_lt lt) hs hS
  refine ⟨f,fun j => (c j).down,guess,?_⟩
  intro E hE
  apply (hit E hE).mono
  rintro δ ⟨m,colors⟩
  exact ⟨m,fun i => (colors (ULift.up i)).mono fun _ h => ⟨h.1,congrArg ULift.down h.2⟩⟩

end InfinitaryCombinatorics
