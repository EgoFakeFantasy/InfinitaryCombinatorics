import InfinitaryCombinatorics.PCF.ContinuousCuts

/-!
# Adaptive comparison along guessed ladders

The requests at a stage may depend on all the earlier comparisons, not
just a fixed list of coordinates. A guessed countable ladder lets us also
impose closure under an operation chosen from the *whole* comparison
sequence, without a bound on the number of countable histories.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {δ : Cardinal.{u}}

/-- Bounded countable ladders, one per index, guessing every club.
The ladder need only be strictly increasing at the successful index. -/
theorem bounded_ladder_guess (hd : δ.IsRegular) (hu : ℵ₁ < δ) :
    ∃ L : Point δ → ℕ → Point δ, (∀ z n, L z n ≤ z) ∧
      ∀ D, IsClub D → ∃ z, StrictMono (L z) ∧ ∀ n, L z n ∈ D := by
  classical
  let S := {z : Point δ | Order.cof (Iio z) = ℵ₀}
  have hs : PcfProject.Stationary S := by
    intro C hC
    obtain ⟨z,hz,h⟩ := club_cof_point isRegular_aleph0 hd (aleph0_lt_aleph_one.trans hu) hC
    exact ⟨z,hz,strictLimitPoints_subset_of_dirSupClosed hC.dirSupClosed h⟩
  obtain ⟨H,hH⟩ := stationary_drop_guess isRegular_aleph_one hd aleph0_lt_aleph_one hu hs
    (fun _ h => h)
  have step (z : Point δ) : ∃ L : ℕ → Point δ, (∀ n, L n ≤ z) ∧
      (z ∈ StrictLimitPoints (H z) → StrictMono L ∧ ∀ n, L n ∈ H z) := by
    by_cases h : z ∈ StrictLimitPoints (H z)
    · obtain ⟨y,hy⟩ := h.1
      have ex (v : Iio z) : ∃ x : Iio z, x.val ∈ H z ∧ v < x := by
        obtain ⟨x,hx,hl,hu⟩ := h.2 _ v.property
        exact ⟨⟨x,hu⟩,hx,hl⟩
      choose next hn hl using ex
      let p : ℕ → Iio z := Nat.rec ⟨y,hy⟩ (fun _ v => next v)
      exact ⟨fun n => (next (p n)).val,fun n => (mem_Iio.mp (next (p n)).property).le,
        fun _ => ⟨strictMono_nat_of_lt_succ (fun n => hl (next (p n))),fun n => hn (p n)⟩⟩
    exact ⟨fun _ => z,fun _ => le_rfl,fun h' => (h h').elim⟩
  choose L hl hg using step
  refine ⟨L,hl,fun D hD => ?_⟩
  obtain ⟨z,_,_,hz,hsub⟩ := hH D hD
  exact ⟨z,(hg z hz).1,fun n => hsub ((hg z hz).2 n)⟩

/-- Read comparisons alternatively in the two products. The stage 3n
is kept free for activating the requests from earlier comparisons. -/
def ladderPairs {Y : Type u} (L : ℕ → Y) (r : Y → Section a)
    (w : Y → Section b) (n : ℕ) : Section a × Section b :=
  (r (L (3*n+1)),w (L (3*n+2)))

/-- The first n entries in reverse order, ready for the next insertion. -/
def pastPairs {Y : Type u} (v : ℕ → Y) : ℕ → List Y
  | 0 => []
  | n+1 => v n :: pastPairs v n

/-- Close simultaneously under a comparison rank, and under operations
selected by every completed ladder. -/
theorem close_ladders (hr : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (hd : δ.IsRegular) (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (L : Point δ → ℕ → Point δ) (hl : ∀ z n, L z n ≤ z)
    (rank : Section a → Section b) (F : (ℕ → Section a × Section b) → Section a)
    (G : (ℕ → Section a × Section b) → Section b → Section b) :
    ∃ (r : Point δ → Section a) (c : Section a)
      (w : Point δ → Section b) (q : Section b),
      (∀ i, ContinuousCut (fun t => r t i) (c i)) ∧
      (∀ x, ContinuousCut (fun t => w t x) (q x)) ∧
      (∀ t u, t < u → ∀ x, rank (r t) x < w u x) ∧
      ∀ z, (∀ i, F (ladderPairs (L z) r w) i < c i) ∧
        ∃ t₀, ∀ t ≥ t₀, ∀ x, G (ladderPairs (L z) r w) (w t) x < q x := by
  classical
  let d : I ⊕ X → Cardinal.{u} := Sum.elim a b
  have hd' : ∀ j, (d j).IsRegular := by rintro (i|x); exact hr i; exact hb x
  have hp : ∀ j, δ < d j := by rintro (i|x); exact ha i; exact hX x
  let fst (v : Section d) : Section a := fun i => v (.inl i)
  let snd (v : Section d) : Section b := fun x => v (.inr x)
  let pairs (t : Point δ) (p : Iio t → Section d) (z : Iio t) :=
    ladderPairs (fun n => (⟨L z.val n,(hl z.val n).trans_lt (mem_Iio.mp z.property)⟩ : Iio t))
      (fun s => fst (p s)) (fun s => snd (p s))
  have req (t : Point δ) (p : Iio t → Section d) (v : Section d) :
      ∃ y : Section d, (∀ x, rank (fst v) x ≤ snd y x) ∧
        ∀ z : Iio t, (∀ i, F (pairs t p z) i < fst y i) ∧
          ∀ x, G (pairs t p z) (snd v) x < snd y x := by
    obtain ⟨u,hu⟩ := section_bound hr (fun i => (initial_small t).trans (ha i))
      (fun z => F (pairs t p z))
    obtain ⟨w,hw⟩ := section_bound hb (fun x => (initial_small t).trans (hX x))
      (fun z => G (pairs t p z) (snd v))
    let y : Section d := fun j => match j with
      | .inl i => u i
      | .inr x => max (rank (fst v) x) (w x)
    exact ⟨y,fun _ => le_max_left _ _,fun z =>
      ⟨hu z,fun x => (hw z x).trans_le (le_max_right _ _)⟩⟩
  choose H hH h' using req
  obtain ⟨u,c,hc,h⟩ := continuous_history hd' hd hp H
  let r (t) := fst (u t)
  let w (t) := snd (u t)
  refine ⟨r,fst c,w,snd c,fun i => hc (.inl i),fun x => hc (.inr x),
    fun t v htv x => (hH t _ (u t) x).trans_lt (h t v htv (.inr x)),?_⟩
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have bound (t : Point δ) (j : I ⊕ X) :
      H t (fun z => u z.val) (u t) j < c j := by
    obtain ⟨v,hv⟩ := exists_gt t
    exact (h t v hv j).trans ((hc j).lt v)
  intro z
  obtain ⟨s,hs⟩ := exists_gt z
  refine ⟨fun i => ?_,s,fun t ht x => ?_⟩
  · exact ((h' s (fun z => u z.val) (u s) ⟨z,hs⟩).1 i).trans (bound s (.inl i))
  · exact ((h' t (fun z => u z.val) (u t) ⟨z,hs.trans_le ht⟩).2 x).trans (bound t (.inr x))

/-- All small requests made from finite histories are met on one ladder.
The two final operations may depend on the entire countable sequence
obtained, not merely a finite initial segment. -/
theorem adaptive_envelope (hr : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (hd : δ.IsRegular) (hu : ℵ₁ < δ) (hi : #I < δ)
    (ha : ∀ i, δ < a i) (hX : ∀ x, δ < b x)
    (rank : Section a → Section b) (f : ∀ x, Point (b x) → Section a) :
    ∃ e : ∀ x, Point (b x) → Section a,
      ∀ C : List (Section a × Section b) → Set X, (∀ l, #(C l) < δ) →
      ∀ (F : (ℕ → Section a × Section b) → Section a)
        (G : (ℕ → Section a × Section b) → Section b → Section b),
      ∃ (v : ℕ → Section a × Section b) (c : Section a)
        (w : Point δ → Section b) (q : Section b),
        (∀ x, ContinuousCut (fun t => w t x) (q x)) ∧
        (∀ n x, rank (v n).1 x < (v n).2 x) ∧
        (∀ n, ∀ x ∈ C (pastPairs v n), ∀ i,
          (v n).1 i < f x ((v n).2 x) i → c i ≤ e x (q x) i) ∧
        (∀ i, F v i < c i) ∧ (∃ t₀, ∀ t ≥ t₀, ∀ x, G v (w t) x < q x) := by
  classical
  have hu' := aleph0_lt_aleph_one.trans hu
  obtain ⟨e,he⟩ := diagonal_envelope hr hd hu' hi ha f
  refine ⟨e,fun C hC F G => ?_⟩
  obtain ⟨L,hL,hg⟩ := bounded_ladder_guess hd hu
  obtain ⟨r,c,w,q,hc,hq,hR,hend⟩ := close_ladders hr hb hd ha hX L hL rank F G
  let pair (s : Point δ) (x : Iio s × Iio s) := (r x.1.val,w x.2.val)
  let A (s) := ⋃ l : List (Iio s × Iio s), C (l.map (pair s))
  have hA (s) : #(A s) < δ := by
    have hp : #(Iio s × Iio s) < δ := by
      rw [mk_prod,lift_id]
      exact mul_lt_of_lt hd.aleph0_le (initial_small s) (initial_small s)
    exact mk_iUnion_le_sum_mk.trans_lt (sum_lt_of_isRegular hd
      ((mk_list_le_max _).trans_lt (max_lt hu' hp)) (fun _ => hC _))
  obtain ⟨D,hD,hcmp⟩ := he r c w q hc hq A hA
  obtain ⟨z,hz,hzD⟩ := hg D hD
  let v := ladderPairs (L z) r w
  have hist (s : Point δ) (n : ℕ) (hs : ∀ k < n, L z (3*k+2) < s) :
      ∃ l, List.map (pair s) l = pastPairs v n := by
    induction n with
    | zero => exact ⟨[],rfl⟩
    | succ n ih =>
      obtain ⟨l,hl⟩ := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
      have h := hs n (Nat.lt_succ_self n)
      let x : Iio s × Iio s :=
        (⟨L z (3*n+1),(hz (Nat.lt_succ_self _)).trans h⟩,⟨L z (3*n+2),h⟩)
      exact ⟨x :: l,by rw [List.map_cons,hl]; rfl⟩
  refine ⟨v,c,w,q,hq,fun n x => hR _ _ (hz (Nat.lt_succ_self (3*n+1))) x,?_,hend z⟩
  intro n x hx
  obtain ⟨l,hl⟩ := hist (L z (3*n)) n (fun k hk => hz (by omega))
  have hmem : x ∈ A (L z (3*n)) := mem_iUnion.mpr ⟨l,by rwa [hl]⟩
  exact hcmp _ _ _ (hz (Nat.lt_succ_self (3*n))) (hz (Nat.lt_succ_self _))
    (hzD _) (hzD _) x hmem

end InfinitaryCombinatorics.PCF
