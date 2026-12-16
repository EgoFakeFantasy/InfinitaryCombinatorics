import InfinitaryCombinatorics.Filters.Blass
import InfinitaryCombinatorics.Invariants.Category

/-!
# Continuous maps between infinite-visit traces

Meza-Alcántara's reduction, as in Chodounský–Guzmán, APAL 172 (2021),
102905, Lemma 16 and Proposition 18. Use the longest certified output
prefix *in the specified target* rather than silently replacing that
target by all finite strings. The positions certified on two distinct
branches need not agree.
-/
namespace InfinitaryCombinatorics.SetIdeal.VisitTrace
open Set

variable {X Y : Type}

/-- Infinitely many visits to a set of finite words. -/
def visits (W : Set (List X)) : Set (ℕ → X) :=
  {x | ∀ m : ℕ, ∃ n ≥ m, PiNat.res x n ∈ W}

def ideal (I : SetIdeal (ℕ → X)) : SetIdeal (List X) where
  Small W := I.Small (· ∈ visits {w | W w})
  empty_small := by
    apply I.subset_small I.empty_small
    intro x hx
    obtain ⟨_,_,e⟩ := hx 0
    exact False.elim e
  subset_small := by
    intro A B small h
    apply I.subset_small small
    intro x hx m
    obtain ⟨n,l,hn⟩ := hx m
    exact ⟨n,l,h _ hn⟩
  union_small := by
    intro A B ha hb
    apply I.subset_small (I.union_small ha hb)
    intro x hx
    by_cases e : x ∈ visits {a | A a}
    · exact Or.inl e
    change ¬ ∀ m : ℕ, ∃ n ≥ m, A (PiNat.res x n) at e
    push Not at e
    obtain ⟨m,hm⟩ := e
    refine Or.inr fun k => ?_
    obtain ⟨n,l,hn⟩ := hx (max m k)
    exact ⟨n,(le_max_right _ _).trans l,Or.resolve_left hn (hm n ((le_max_left _ _).trans l))⟩

/-- Uniformly decided at this input prefix. Limiting the length by
the input length leaves a finite set of possible lengths. -/
def Certifies (F : (ℕ → Y) → ℕ → X) (W : Set (List X)) (s : List Y) (t : List X) : Prop :=
  t.length ≤ s.length ∧ t ∈ W ∧ ∀ x, PiNat.res x s.length = s → PiNat.res (F x) t.length = t

/-- No claim is made at nodes where there is no certified word. -/
def Schedule (F : (ℕ → Y) → ℕ → X) (W : Set (List X)) (f : List Y → List X) : Prop :=
  ∀ s, f s ∈ W ∧ ∀ t, Certifies F W s t → Certifies F W s (f s) ∧ t.length ≤ (f s).length

theorem schedule (F : (ℕ → Y) → ℕ → X) {W : Set (List X)} (ne : W.Nonempty) :
    ∃ f, Schedule F W f := by
  classical
  have step (s : List Y) :
      ∃ t ∈ W, ∀ u, Certifies F W s u → Certifies F W s t ∧ u.length ≤ t.length := by
    let D := List.length '' {t | Certifies F W s t}
    have fd : D.Finite := (finite_le_nat s.length).subset (by
      rintro i ⟨t,ht,rfl⟩
      exact ht.1)
    by_cases h : D.Nonempty
    · obtain ⟨k,⟨t,ht,rfl⟩,mx⟩ := Set.exists_max_image D id fd h
      exact ⟨t,ht.2.1,fun u hu => ⟨ht,mx _ ⟨u,hu,rfl⟩⟩⟩
    obtain ⟨a,ha⟩ := ne
    exact ⟨a,ha,fun u hu => False.elim (h ⟨_,u,hu,rfl⟩)⟩
  choose f hf h using step
  exact ⟨f,fun s => ⟨hf s,h s⟩⟩

variable {F : (ℕ → Y) → ℕ → X} {W : Set (List X)} {f : List Y → List X}

/-- A direct modulus-free finite-prefix formulation. -/
def Reads (F : (ℕ → Y) → ℕ → X) : Prop :=
  ∀ x k, ∃ m, ∀ y, PiNat.res y m = PiNat.res x m → PiNat.res (F y) k = PiNat.res (F x) k

theorem reads_of_continuous [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [DiscreteTopology Y] (hc : Continuous F) : Reads F := by
  intro x k
  have op := (PiNat.isOpen_cylinder _ (F x) k).preimage hc
  obtain ⟨_,⟨z,n,rfl⟩,mem,sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders _).exists_subset_of_mem_open
      (show x ∈ F ⁻¹' PiNat.cylinder (F x) k from PiNat.self_mem_cylinder _ _) op
  refine ⟨n,fun y e => ?_⟩
  rw [PiNat.cylinder_eq_res] at mem sub
  have h : y ∈ {v | PiNat.res v n = PiNat.res z n} := e.trans mem
  have l : F y ∈ PiNat.cylinder (F x) k := sub h
  rwa [PiNat.cylinder_eq_res] at l

theorem restrict_eq {x y : ℕ → X} {m n : ℕ} (l : m ≤ n)
    (e : PiNat.res x n = PiNat.res y n) : PiNat.res x m = PiNat.res y m :=
  PiNat.res_eq_res.mpr fun _ h => PiNat.res_eq_res.mp e (h.trans_le l)

/-- The required input length works throughout a whole cylinder, also
at all later levels. -/
theorem Schedule.reads (hf : Schedule F W f) (hc : Reads F)
    (hit : ∀ x, F x ∈ visits W) (x : ℕ → Y) (k : ℕ) :
    ∃ m, ∀ y, PiNat.res y m = PiNat.res x m → ∀ n ≥ m,
      k ≤ (f (PiNat.res y n)).length ∧
      PiNat.res (F y) (f (PiNat.res y n)).length = f (PiNat.res y n) := by
  obtain ⟨i,le,hi⟩ := hit x k
  obtain ⟨j,hj⟩ := hc x i
  refine ⟨max i j,fun y e n l => ?_⟩
  have cert : Certifies F W (PiNat.res y n) (PiNat.res (F x) i) := by
    refine ⟨by simp only [PiNat.res_length];exact (le_max_left _ _).trans l,hi,?_⟩
    simp only [PiNat.res_length]
    exact fun z eq => hj z (restrict_eq (le_max_right _ _) ((restrict_eq l eq).trans e))
  obtain ⟨h,mx⟩ := (hf _).2 _ cert
  rw [PiNat.res_length] at mx
  exact ⟨le.trans mx,h.2.2 y (by rw [PiNat.res_length])⟩

theorem Schedule.transfer (hf : Schedule F W f) (hc : Reads F)
    (hit : ∀ x, F x ∈ visits W) (a : Set (List X)) :
    visits (f ⁻¹' a) ⊆ F ⁻¹' visits (a ∩ W) := by
  intro x hx k
  obtain ⟨m,hm⟩ := hf.reads hc hit x k
  obtain ⟨n,l,hn⟩ := hx m
  obtain ⟨ge,eq⟩ := hm x rfl n l
  refine ⟨_,ge,?_⟩
  rw [eq]
  exact ⟨hn,(hf _).1⟩

end InfinitaryCombinatorics.SetIdeal.VisitTrace
