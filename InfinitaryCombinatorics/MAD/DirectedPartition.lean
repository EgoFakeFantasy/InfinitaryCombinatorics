import InfinitaryCombinatorics.MAD.TransversalBlocker
import InfinitaryCombinatorics.MAD.Silver
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.Partition

/-!
# Arrows between partitions

BGHR, arXiv:2206.14936, Definitions 75–76 and Lemma 79. Each arrow
implies two eventual finite-row bounds. In the constant-parent case
the reverse bound omits that parent, as it must.
-/

namespace InfinitaryCombinatorics.MADTheory.RowPartition
open Set

structure Part where
  row : ℕ → Set ℕ
  inf : ∀ i, (row i).Infinite
  dis : Pairwise fun i j => Disjoint (row i) (row j)
  cover : ∀ n, ∃ i, n ∈ row i

def Light (C D : Part) : Prop := ∃ k, ∀ i ≥ k, FiniteRowTrace D.row (C.row i)

def Arrow (C D : Part) : Prop :=
  (∃ k, ∀ i ≥ k, ∀ j, (C.row i ∩ D.row j).Finite) ∨
  (∃ k j, ∀ i ≥ k, AlmostSubset (C.row i) (D.row j)) ∨
  ∃ k, ∃ f : ℕ → ℕ, InjOn f (Ici k) ∧ ∀ i ≥ k, AlmostSubset (C.row i) (D.row (f i))

theorem Part.cross (D : Part) {a : Set ℕ} {i j : ℕ} (ha : AlmostSubset a (D.row i))
    (ne : i ≠ j) : (a ∩ D.row j).Finite :=
  ha.subset fun _ h => ⟨h.1,fun m => disjoint_left.mp (D.dis ne) m h.2⟩

theorem Part.light (D : Part) {a : Set ℕ} {i : ℕ} (ha : AlmostSubset a (D.row i)) :
    FiniteRowTrace D.row a :=
  (finiteRowTrace_iff _).mpr ⟨i+1,fun _ h => D.cross ha (ne_of_lt h)⟩

theorem Arrow.light {C D : Part} (h : Arrow C D) : Light C D := by
  rcases h with ⟨k,hk⟩ | ⟨k,j,hk⟩ | ⟨k,_,_,hk⟩
  · exact ⟨k,fun i hi => (finiteRowTrace_iff _).mpr ⟨0,fun j _ => hk i hi j⟩⟩
  · exact ⟨k,fun i hi => D.light (hk i hi)⟩
  exact ⟨k,fun i hi => D.light (hk i hi)⟩

theorem Arrow.reverse_light {C D : Part} (h : Arrow C D) : Light D C := by
  rcases h with ⟨k,hk⟩ | ⟨k,j,hk⟩ | ⟨k,f,hin,hk⟩
  · exact ⟨0,fun j _ => (finiteRowTrace_iff _).mpr
      ⟨k,fun i hi => by rw [inter_comm]; exact hk i hi j⟩⟩
  · exact ⟨j+1,fun n hn => (finiteRowTrace_iff _).mpr
      ⟨k,fun i hi => by rw [inter_comm]; exact D.cross (hk i hi) (ne_of_lt hn)⟩⟩
  refine ⟨0,fun j _ => (finiteRowTrace_iff _).mpr ?_⟩
  by_cases ex : ∃ n ≥ k, f n = j
  · obtain ⟨n,hn,rfl⟩ := ex
    refine ⟨n+1,fun i hi => ?_⟩
    have le := hn.trans (Nat.le_of_succ_le hi)
    rw [inter_comm]
    exact D.cross (hk i le) fun e => (ne_of_gt hi) (hin le hn e)
  exact ⟨k,fun i hi => by rw [inter_comm]; exact D.cross (hk i hi) (fun e => ex ⟨i,hi,e⟩)⟩

theorem self_light (D : Part) : Light D D :=
  ⟨0,fun i _ => D.light (i := i) (AlmostSubset.refl _)⟩

theorem canon_once (g : ℕ → ℕ) {X : Set ℕ} (hx : X.Infinite) :
    ∃ Y ⊆ X, Y.Infinite ∧ ((∃ j, ∀ i ∈ Y, g i = j) ∨ InjOn g Y) := by
  let c : PairColoring ℕ Bool := ⟨fun i j => decide (g i = g j),fun i j => by simp [eq_comm]⟩
  obtain ⟨Y,sy,hy,k,hk⟩ := SetIdeal.finite_happy.ramsey (x := X) hx c
  have inf : Y.Infinite := hy
  refine ⟨Y,sy,inf,?_⟩
  cases k with
  | false =>
    right
    intro i hi j hj e
    by_contra ne
    have := hk i hi j hj ne
    simp [c,e] at this
  | true =>
    obtain ⟨j,hj⟩ := inf.nonempty
    refine Or.inl ⟨g j,fun i hi => ?_⟩
    by_cases e : i = j
    · rw [e]
    simpa [c] using hk i hi j hj e

theorem canon_all (F : Set (ℕ → ℕ)) (cf : F.Countable) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∀ g ∈ F, ∃ k,
      (∃ j, ∀ i ≥ k, g (w i) = j) ∨ InjOn (g ∘ w) (Ici k) := by
  obtain ⟨f,eq⟩ := (cf.insert id).exists_eq_range (insert_nonempty _ _)
  let V := {X : Set ℕ // X.Infinite}
  have step (n : ℕ) (x : V) : ∃ y : V, y.val ⊆ x.val ∧
      ((∃ j, ∀ i ∈ y.val, f n i = j) ∨ InjOn (f n) y.val) := by
    obtain ⟨y,s,h,k⟩ := canon_once (f n) x.property
    exact ⟨⟨y,h⟩,s,k⟩
  choose t sub ok using step
  let v (n : ℕ) := Nat.rec (motive := fun _ => V) ⟨univ,infinite_univ⟩ t n
  let Q (n : ℕ) := (v n).val
  have hQ : Antitone Q := antitone_nat_of_succ_le fun n => sub n (v n)
  obtain ⟨b,hi,hb⟩ := diagonal_infinite hQ (fun n => (v n).property)
  let w := Nat.nth b.Mem
  have hw : StrictMono w := Nat.nth_strictMono (p := (· ∈ b)) hi
  refine ⟨w,hw,fun g hg => ?_⟩
  obtain ⟨n,rfl⟩ := show g ∈ range f from eq ▸ mem_insert_of_mem _ hg
  obtain ⟨k,hk⟩ := (show (b \ Q (n+1)).Finite from hb (n+1)).bddAbove
  have mem (i : ℕ) (le : k+1 ≤ i) : w i ∈ Q (n+1) := by
    by_contra h
    exact Nat.not_succ_le_self k ((le.trans (hw.id_le i)).trans
      (hk ⟨Nat.nth_mem_of_infinite (p := (· ∈ b)) hi i,h⟩))
  refine ⟨k+1,?_⟩
  rcases ok n (v n) with ⟨j,hj⟩ | inj
  · exact Or.inl ⟨j,fun i hi => hj _ (mem i hi)⟩
  exact Or.inr fun i hi j hj e => hw.injective (inj (mem i hi) (mem j hj) e)

end InfinitaryCombinatorics.MADTheory.RowPartition

/-!
# A full partition from separated undecorated rows

BGHR Lemma 79, the final thinning step, independently of the source
of the rows. The output is a genuine exhaustive partition. Every
row is only required to agree modulo finite with its source.
-/

namespace InfinitaryCombinatorics.MADTheory.RowPartition
open Set
variable {Y : ℕ → Set ℕ} {K : Set Part}

/-- The two possibilities at a single row. -/
def Tame (D : Part) (a : Set ℕ) : Prop :=
  (∀ j, (a ∩ D.row j).Finite) ∨ ∃ j, AlmostSubset a (D.row j)

/-- The value zero marks orthogonality. All other labels code a parent. -/
def Labelled (D : Part) (a : Set ℕ) (l : ℕ) : Prop :=
  (l = 0 → ∀ j, (a ∩ D.row j).Finite) ∧
  ∀ j, l = j+1 → AlmostSubset a (D.row j)

theorem label (D : Part) (a : Set ℕ) : ∃ l, Tame D a → Labelled D a l := by
  by_cases ex : ∃ j, AlmostSubset a (D.row j)
  · obtain ⟨j,hj⟩ := ex
    refine ⟨j+1,fun _ => ⟨fun h => by contradiction,fun i e => ?_⟩⟩
    rw [← Nat.succ.inj e]
    exact hj
  exact ⟨0,fun h => ⟨fun _ => h.resolve_right ex,fun _ e => by contradiction⟩⟩

theorem arrow_of_labels {C D : Part} {f w : ℕ → ℕ}
    (hw : StrictMono w) (eq : ∀ i, AlmostEqual (C.row i) (Y (w i)))
    (labels : ∀ n, Tame D (Y n) → Labelled D (Y n) (f n))
    (ht : ∃ k, ∀ i ≥ k, Tame D (Y i))
    (canon : ∃ k, (∃ j, ∀ i ≥ k, f (w i) = j) ∨ InjOn (f ∘ w) (Ici k)) :
    Arrow C D := by
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := canon
  have use (i : ℕ) (hi : max a b ≤ i) : Labelled D (Y (w i)) (f (w i)) :=
    labels _ (ha _ (((le_max_left _ _).trans hi).trans (hw.id_le _)))
  rcases hb with ⟨j,hj⟩ | hg
  · cases j with
    | zero =>
      exact Or.inl ⟨max a b,fun i hi j =>
        finite_change_inter ((use i hi).1 (hj i ((le_max_right _ _).trans hi)) j)
          (eq i).1 (AlmostSubset.refl _)⟩
    | succ j =>
      exact Or.inr (Or.inl ⟨max a b,j,fun i hi =>
        (eq i).1.trans ((use i hi).2 _ (hj i ((le_max_right _ _).trans hi)))⟩)
  have fresh : ∃ c ≥ max a b, ∀ i ≥ c, f (w i) ≠ 0 := by
    by_cases h : ∃ i ≥ max a b, f (w i) = 0
    · obtain ⟨i,hi,he⟩ := h
      have le := (le_max_right a b).trans hi
      refine ⟨i+1,hi.trans (Nat.le_succ _),fun j hj h' => ?_⟩
      exact (ne_of_lt hj) (hg le (le.trans (Nat.le_of_succ_le hj)) (he.trans h'.symm))
    exact ⟨max a b,le_rfl,fun i hi h' => h ⟨i,hi,h'⟩⟩
  obtain ⟨c,hc,hf⟩ := fresh
  let g (i : ℕ) := f (w i) - 1
  have suc (i : ℕ) (hi : c ≤ i) : f (w i) = g i + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (hf _ hi))).symm
  have le (i : ℕ) (hi : c ≤ i) := (le_max_right a b).trans (hc.trans hi)
  refine Or.inr (Or.inr ⟨c,g,?_,fun i hi =>
    (eq i).1.trans ((use i (hc.trans hi)).2 _ (suc i hi))⟩)
  intro i hi j hj e
  exact hg (le i hi) (le j hj)
    ((suc _ hi).trans ((congrArg (fun n => n+1) e).trans (suc _ hj).symm))

theorem make_partition (hi : ∀ i, (Y i).Infinite)
    (hd : ∀ i j, i ≠ j → (Y i ∩ Y j).Finite) (ck : K.Countable)
    (ht : ∀ D ∈ K, ∃ k, ∀ i ≥ k, Tame D (Y i)) :
    ∃ w : ℕ → ℕ, StrictMono w ∧ ∃ C : Part,
      (∀ i, AlmostEqual (C.row i) (Y (w i))) ∧ ∀ D ∈ K, Arrow C D := by
  choose f hf using fun D (i : ℕ) => label D (Y i)
  obtain ⟨w,hw,canon⟩ := canon_all _ (ck.image f)
  let Z := Y ∘ w
  have zp (i j) (ne : i ≠ j) : (Z i ∩ Z j).Finite := hd _ _ (hw.injective.ne ne)
  let C : Part := ⟨partitionPart Z,partitionPart_infinite Z zp (fun i => hi (w i)),
    fun _ _ ne => partitionPart_disjoint Z ne,
    fun n => mem_iUnion.mp (show n ∈ ⋃ i, partitionPart Z i by rw [partitionPart_cover]; trivial)⟩
  have eq (i) : AlmostEqual (C.row i) (Y (w i)) := partitionPart_almostEqual Z zp i
  exact ⟨w,hw,C,eq,fun D hD => arrow_of_labels hw eq (hf D) (ht D hD)
    (canon _ (mem_image_of_mem _ hD))⟩

end InfinitaryCombinatorics.MADTheory.RowPartition
