import InfinitaryCombinatorics.MAD.ResidualLayout

/-!
# Packet fusion and the orthogonal extension lemma

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Lemma 71 and the
common diagonal construction in Lemmas 71–72. A packet is placed strictly
before the reserved row. All later packets start strictly after it.
-/

namespace InfinitaryCombinatorics.MADTheory.Residual
open Set BlockDensity
noncomputable section

variable {A : Set (Set ℕ)} {X : Set ℕ}

structure Packet (c : Set ℕ) (n r : ℕ) (s : Set ℕ) : Prop where
  fin : s.Finite
  live : s.Nonempty
  avoid : Disjoint s c
  start : ∀ x ∈ s, cut r ≤ x
  space : ∀ i, ((row i : Set ℕ) ∩ s).Nonempty → n < (rest (c ∪ s) i).card

/-- Any finite forbidden collection of rows may also be discarded. -/
def barrier (c : Set ℕ) (r d : ℕ) :=
  c ∪ (Iio (cut r) ∪ ⋃ i ∈ {j | (rest c j).card ≤ d}, (row i : Set ℕ))

theorem barrier_small (h : Stable A) {c : Set ℕ} (hc : InIdeal A c) (r d : ℕ) :
    InIdeal A (barrier c r d) :=
  hc.union (inIdeal_of_finite _ ((finite_lt_nat _).union
    (((h c hc).width d).biUnion (fun _ _ => Finset.finite_toSet _))))

theorem outside {c : Set ℕ} {r d x : ℕ} (e : x ∉ barrier c r d) :
    x ∉ c ∧ cut r ≤ x ∧ ∀ i, x ∈ row i → d < (rest c i).card :=
  ⟨fun m => e (Or.inl m),le_of_not_gt (fun l => e (Or.inr (Or.inl l))),
    fun i m => lt_of_not_ge fun l => e (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨i,l,m⟩)))⟩

/-- The same old ideal controls both the reserved rows and the widths. -/
theorem fuse (h : Stable A) (hc : A.Countable) (P : ℕ → Set ℕ → Prop)
    (step : ∀ n r c, InIdeal A c → ∃ s, Packet c n r s ∧ P n s) :
    ∃ z : Set ℕ, z.Infinite ∧ z ∈ Orthogonal A ∧ Stable (insert z A) ∧
      (∀ n, ∃ s ⊆ z, P n s) ∧ (∀ x ∈ z, ∃ n s, x ∈ s ∧ P n s) := by
  classical
  obtain ⟨B,mono,sm,cof⟩ := countable_parents hc
  have pick (n r) : ∃ s u, Packet (B n) n r s ∧ P n s ∧ r ≤ u ∧
      Disjoint (row u : Set ℕ) (B n) ∧ ∀ x ∈ s, x < cut u := by
    obtain ⟨s,l,p⟩ := step n r _ (sm n)
    obtain ⟨N,b⟩ := l.fin.bddAbove
    obtain ⟨u,m,a⟩ := (h _ (sm n)).skip (max r (N+1))
    exact ⟨s,u,l,p,(max_le_iff.mp m).1,a,fun _ k => (b k).trans_lt
      ((show N < u from (max_le_iff.mp m).2).trans_le (cut_inc.id_le _))⟩
  choose S U pack ok le dis below using pick
  let r (n : ℕ) : ℕ := Nat.rec 0 (fun j a => U j a + 1) n
  let s (n) := S n (r n)
  let u (n) := U n (r n)
  have su (n) : r (n+1) = u n + 1 := rfl
  have inc : StrictMono r := strictMono_nat_of_lt_succ fun n => Nat.lt_succ_of_le (le n _)
  have left (n) (x) (m : x ∈ s n) : cut (r n) ≤ x := (pack n _).start _ m
  have right (n) (x) (m : x ∈ s n) : x < cut (u n) := below _ _ _ m
  let z := ⋃ n, s n
  have live : z.Infinite := by
    apply infinite_of_forall_exists_gt
    intro n
    obtain ⟨x,m⟩ := (pack (n+1) (r (n+1))).live
    exact ⟨x,mem_iUnion.mpr ⟨n+1,m⟩,(inc.id_le _).trans ((cut_inc.id_le _).trans
      (left (n+1) x m))⟩
  have orth : z ∈ Orthogonal A := by
    intro a ma
    obtain ⟨j,g⟩ := cof a (inIdeal_of_mem ma)
    apply ((finite_lt_nat j).biUnion (fun n _ => (pack n (r n)).fin)).subset
    rintro x ⟨m,p⟩
    obtain ⟨n,l⟩ := mem_iUnion.mp m
    exact mem_iUnion₂.mpr ⟨n,lt_of_not_ge (fun k =>
      disjoint_left.mp (pack n _).avoid l (mono k (g p))),l⟩
  have span (i n x : ℕ) (m : x ∈ row i) (p : x ∈ s n) : r n ≤ i ∧ i < u n :=
    ⟨Nat.le_of_lt_succ (cut_inc.lt_iff_lt.mp ((left _ _ p).trans_lt (Finset.mem_Ico.mp m).2)),
      cut_inc.lt_iff_lt.mp ((Finset.mem_Ico.mp m).1.trans_lt (right _ _ p))⟩
  have only {i n : ℕ} (l : r n ≤ i) (v : i < u n) :
      ∀ x ∈ row i, x ∈ z → x ∈ s n := by
    intro x m k
    obtain ⟨j,q⟩ := mem_iUnion.mp k
    obtain ⟨a,b⟩ := span i j x m q
    rcases lt_trichotomy j n with e | e | e
    · exact b.not_ge ((Nat.le_succ _).trans ((inc.monotone e).trans l)) |>.elim
    · exact e ▸ q
    exact v.not_ge ((Nat.le_succ _).trans ((inc.monotone e).trans a)) |>.elim
  have stable : Stable (insert z A) := by
    intro t mt
    obtain ⟨j,q⟩ := cof _ (peel mt)
    have cover : t ⊆ B j ∪ z := fun _ k => or_iff_not_imp_right.mpr fun m => q ⟨k,m⟩
    refine Room.subset ?_ cover
    constructor
    · intro d
      let N := max j d
      refine (((h (B j) (sm j)).width d).union (finite_lt_nat (r N))).subset ?_
      intro i m
      rcases lt_or_ge i (r N) with v|v'
      · exact Or.inr v
      have v := v'.not_gt
      apply Or.inl
      by_cases w : ((row i : Set ℕ) ∩ z).Nonempty
      · obtain ⟨x,k,p⟩ := w
        obtain ⟨n,l⟩ := mem_iUnion.mp p
        obtain ⟨lo,hi⟩ := span i n x k l
        have nn : N ≤ n := le_of_not_gt fun lt =>
          v (hi.trans_le ((Nat.le_succ _).trans (inc.monotone lt)))
        have pos := (pack n (r n)).space i ⟨x,k,l⟩
        have sub : rest (B n ∪ s n) i ⊆ rest (B j ∪ z) i := by
          intro y my
          obtain ⟨a,b⟩ := mem_rest.mp my
          exact mem_rest.mpr ⟨a,fun g => b (g.imp (fun y' =>
            mono ((le_max_left _ _).trans nn) y') (only lo hi y a))⟩
        exact ((lt_of_le_of_lt ((le_max_right _ _).trans nn) pos).not_ge
          ((Finset.card_le_card sub).trans m)).elim
      refine le_trans (Finset.card_le_card ?_) m
      intro x k
      obtain ⟨a,b⟩ := mem_rest.mp k
      exact mem_rest.mpr ⟨a,fun g => g.elim b (fun p => w ⟨x,a,p⟩)⟩
    intro N
    let n := max j N
    have e : n ≤ u n := (inc.id_le n).trans (le _ _)
    refine ⟨u n,(le_max_right _ _).trans e,disjoint_left.mpr ?_⟩
    intro x m p
    rcases p with a | a
    · exact disjoint_left.mp (dis n _) m (mono (le_max_left j N) a)
    obtain ⟨i,l⟩ := mem_iUnion.mp a
    obtain ⟨lo,hi⟩ := span (u n) i x m l
    rcases lt_or_ge n i with k | k
    · exact Nat.not_succ_le_self _ ((inc.monotone k).trans lo)
    have g : u i + 1 ≤ u n + 1 := inc.monotone (Nat.succ_le_succ k)
    exact hi.not_ge (Nat.le_of_succ_le_succ g)
  refine ⟨z,live,orth,stable,fun n => ⟨s n,subset_iUnion _ n,ok _ _⟩,?_⟩
  intro x m
  obtain ⟨n,p⟩ := mem_iUnion.mp m
  exact ⟨n,s n,p,ok _ _⟩

/-- Lemma 71. -/
theorem orthogonal_extension (h : Stable A) (hc : A.Countable) (ha : ADFamily A)
    (hi : X.Infinite) (ho : X ∈ Orthogonal A) :
    ∃ z ⊆ X, z.Infinite ∧ z ∈ Orthogonal A ∧ ADFamily (insert z A) ∧ Stable (insert z A) := by
  have step (n r : ℕ) (c) (m : InIdeal A c) :
      ∃ s, Packet c n r s ∧ s ⊆ X := by
    obtain ⟨x,u,v⟩ := ((add_outside_small ha hi ho (barrier_small h m r (n+1))).1).nonempty
    obtain ⟨no,start,good⟩ := outside v
    refine ⟨{x},⟨finite_singleton _,singleton_nonempty _,disjoint_singleton_left.mpr no,
      by rintro _ rfl; exact start,?_⟩,singleton_subset_iff.mpr u⟩
    rintro i ⟨y,p,q⟩
    have e : y = x := q
    subst y
    have sub : (rest c i).erase x ⊆ rest (c ∪ {x}) i := by
      intro t k
      obtain ⟨ne,f⟩ := Finset.mem_erase.mp k
      exact mem_rest.mpr ⟨(mem_rest.mp f).1,not_or.mpr ⟨(mem_rest.mp f).2,ne⟩⟩
    have l := good i p
    have eq := Finset.card_erase_of_mem (mem_rest.mpr ⟨p,no⟩ : x ∈ rest c i)
    exact lt_of_lt_of_le (by omega) (Finset.card_le_card sub)
  obtain ⟨z,l,k,t,_,p⟩ := fuse h hc (fun _ s => s ⊆ X) step
  refine ⟨z,?_,l,k,ad_insert_orthogonal ha l k,t⟩
  intro x m
  obtain ⟨_,_,u,v⟩ := p x m
  exact v u

end
end InfinitaryCombinatorics.MADTheory.Residual
