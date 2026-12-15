import InfinitaryCombinatorics.Invariants.PatternPacking
import InfinitaryCombinatorics.Invariants.Slaloms

/-!
# Infinite agreement and the covering number of the meagre ideal

Raghavan, *Maximal almost disjoint families of functions*, Theorems 18
and 20. We work with the actual meagre ideal on Cantor space. The
finite-packet argument and moving-window partition follow the ideas of
Bartoszyński, *Invariants of measure and category*, §4. No definability
of any of the indexed families is assumed here.
-/
namespace InfinitaryCombinatorics.MADTheory.EDCategory
open Set Cardinal SetIdeal Invariants Invariants.Cichon Invariants.Localization

variable {ι : Type}

/-- Every indexed family admits a single function meeting each member
on infinitely many arguments. -/
def Matches (ι : Type) : Prop :=
  ∀ u : ι → ℕ → ℕ, ∃ h : ℕ → ℕ, ∀ i, {n | u i n = h n}.Infinite

def PartialMatches (ι : Type) : Prop :=
  ∀ s : ι → Set ℕ, (∀ i, (s i).Infinite) →
  ∀ u : ι → ℕ → ℕ, ∃ h : ℕ → ℕ, ∀ i, {n ∈ s i | u i n = h n}.Infinite

/-- At stage n, n + 1 distinct candidates suffice to avoid all previous
choices. We need distinct choices, not a strictly increasing sequence. -/
theorem fresh (u : ∀ n : ℕ, Fin (n+1) → ℕ) (inj : ∀ n, Function.Injective (u n)) :
    ∃ j : ∀ n, Fin (n+1), Function.Injective (fun n => u n (j n)) := by
  classical
  have pick (n : ℕ) (a : Finset ℕ) : ∃ i, a.card ≤ n → u n i ∉ a := by
    by_cases ha : a.card ≤ n
    · have lt : a.card < (Finset.univ.image (u n)).card := by
        rw [Finset.card_image_of_injective _ (inj n),Finset.card_univ,Fintype.card_fin]
        exact Nat.lt_succ_of_le ha
      obtain ⟨_,hx,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i,fun _ => hn⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose chooseAt avoids using pick
  let a : ℕ → Finset ℕ := Nat.rec ∅ fun n S => insert (u n (chooseAt n S)) S
  let j (n) := chooseAt n (a n)
  have step (n) : a (n+1) = insert (u n (j n)) (a n) := rfl
  have bound (n) : (a n).card ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [step]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
  have mono : Monotone a := monotone_nat_of_le_succ fun n => by
    rw [step]; exact Finset.subset_insert _ _
  have freshAt {m n} (lt : m < n) : u m (j m) ≠ u n (j n) := by
    intro eq
    apply avoids n (a n) (bound n)
    change u n (j n) ∈ a n
    rw [← eq]
    apply (show a (m+1) ⊆ a n from mono lt)
    rw [step]
    exact Finset.mem_insert_self _ _
  refine ⟨j,fun m n eq => ?_⟩
  exact le_antisymm (le_of_not_gt fun lt => freshAt lt eq.symm)
    (le_of_not_gt fun lt => freshAt lt eq)

/-- Agreement on an encoded finite packet gives one *new* agreement on
the prescribed partial domain. -/
theorem Matches.partialMatches (h : Matches ι) : PartialMatches ι := by
  classical
  intro s hs u
  let P (n : ℕ) := {p : Fin (n+1) → ℕ × ℕ // Function.Injective (fun j => (p j).1)}
  haveI (n : ℕ) : Nonempty (P n) := ⟨⟨fun j => (j.val,0),Fin.val_injective⟩⟩
  choose enc hi using fun n => Countable.exists_injective_nat (P n)
  let e (i) := (hs i).natEmbedding _
  let t (i) (n : ℕ) : P n :=
    ⟨fun j => ((e i j.val).val,u i (e i j.val).val),
      fun _ _ he => Fin.val_injective ((e i).injective (Subtype.ext he))⟩
  obtain ⟨g,hg⟩ := h fun i n => enc n (t i n)
  let v (n) : P n := Function.invFun (enc n) (g n)
  obtain ⟨j,hj⟩ := fresh (fun n k => ((v n).val k).1) (fun n => (v n).property)
  let x (n) := ((v n).val (j n)).1
  let y (n) := ((v n).val (j n)).2
  have ex : Function.Injective x := hj
  refine ⟨Function.extend x y 0,fun i => ?_⟩
  apply ((hg i).image ex.injOn).mono
  rintro _ ⟨n,hn,rfl⟩
  have eq : v n = t i n := by
    change enc n (t i n) = g n at hn
    exact (congrArg (Function.invFun (enc n)) hn.symm).trans
      (Function.leftInverse_invFun (hi n) _)
  change x n ∈ s i ∧ u i (x n) = Function.extend x y 0 (x n)
  rw [ex.extend_apply]
  unfold x y
  rw [eq]
  exact ⟨(e i _).property,rfl⟩

/-- A fresh column of bits at every n. A whole moving window tests
the unary code of the answer, even though columns can interleave. -/
theorem matches_of_lt (small : #ι < covering category) : Matches ι := by
  classical
  intro u
  let p (i : ι) (n m : ℕ) := decide (m = Nat.pair n (u i n))
  let f (i : ι) (n : ℕ) := Nat.pair n (u i n)
  let a (i) := avoid (p i) (f i)
  have left : ∃ x : Real₂, ∀ i, x ∉ a i := by
    by_contra! bad
    have cover : Cover category (range a) := by
      refine ⟨?_,eq_univ_of_forall fun x => ?_⟩
      · rintro _ ⟨i,rfl⟩
        exact avoid_small _ _
      obtain ⟨i,hi⟩ := bad x
      exact ⟨a i,mem_range_self _,hi⟩
    exact small.not_ge ((minimumSize_le cover).trans mk_range_le)
  obtain ⟨x,hx⟩ := left
  let h (n) := if he : ∃ k, x (Nat.pair n k) = true then Nat.find he else 0
  refine ⟨h,fun i fin => ?_⟩
  obtain ⟨N,hN⟩ := fin.bddAbove
  apply hx i
  refine ⟨N+1,fun n hn hit => ?_⟩
  have goal : x (Nat.pair n (u i n)) = true := by
    rw [hit _ (Nat.left_le_pair _ _) le_rfl]
    simp [p]
  have he : ∃ k, x (Nat.pair n k) = true := ⟨_,goal⟩
  have eq : u i n = h n := by
    unfold h
    rw [dif_pos he]
    refine le_antisymm (le_of_not_gt fun lt => ?_) (Nat.find_min' he goal)
    have low := Nat.pair_lt_pair_right n lt
    have bad := hit _ (Nat.left_le_pair n (Nat.find he)) low.le
    simp [Nat.find_spec he,p,low.ne] at bad
  exact Nat.not_succ_le_self N (hn.trans (hN eq))

/-- Every window can be placed entirely in one block for infinitely
many starting places (not necessarily for all large starting places). -/
theorem window_partition (h : Matches ι) (f : ι → ℕ → ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 = 0 ∧
      ∀ i, {k | ∃ n ≥ a k, f i n < a (k+1)}.Infinite := by
  classical
  let g (i n) := max n (f i n) + 1
  have lt (i n) : f i n < g i n := Nat.lt_succ_of_le (le_max_right _ _)
  obtain ⟨b,hb⟩ := h fun i n => g i (g i n)
  let a := stop b 0
  have mono : StrictMono a := stop_lt b 0
  refine ⟨a,mono,rfl,fun i fin => ?_⟩
  obtain ⟨N,hN⟩ := fin.bddAbove
  obtain ⟨n,hn,high⟩ := infinite_tail_point (hb i) (a (N+1))
  have ex : ∃ k, n < a (k+1) := ⟨n,mono.id_le (n+1)⟩
  let k := Nat.find ex
  have upper : n < a (k+1) := Nat.find_spec ex
  have lower : a k ≤ n := by
    by_cases e : k = 0
    · rw [e]; exact Nat.zero_le _
    have lt : k - 1 < Nat.find ex := Nat.sub_lt (Nat.pos_of_ne_zero e) Nat.one_pos
    have hlow : ¬ n < a (k-1+1) := Nat.find_min ex lt
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at hlow
    exact le_of_not_gt hlow
  have large : N < k := Nat.lt_of_succ_lt_succ (mono.lt_iff_lt.mp (high.trans_lt upper))
  by_cases hfit : g i n ≤ a (k+1)
  · exact large.not_ge (hN (show k ∈ {k | ∃ n ≥ a k, f i n < a (k+1)}
      from ⟨n,lower,(lt i n).trans_le hfit⟩))
  have bound : b n < a (k+1+1) := by
    change b n < stop b 0 (k+1+1)
    rw [stop]
    exact Nat.lt_succ_of_le (le_hull b upper.le)
  change g i (g i n) = b n at hn
  exact (large.trans (Nat.lt_succ_self k)).not_ge
    (hN (show k+1 ∈ {k | ∃ n ≥ a k, f i n < a (k+1)} from
      ⟨g i n,(lt_of_not_ge hfit).le,(lt _ _).trans (hn.trans_lt bound)⟩))

/-- Escape a family of moving-window tests by matching only on the
blocks on which a requested pattern fits. -/
theorem escape_patterns (h : Matches ι) (p : ι → Pattern) (f : ι → ℕ → ℕ) :
    ∃ x : Real₂, ∀ i, x ∉ avoid (p i) (f i) := by
  classical
  obtain ⟨a,mono,_,ha⟩ := window_partition h f
  let S (i : ι) := {k | ∃ n ≥ a k, f i n < a (k+1)}
  have point (i k) : ∃ n, k ∈ S i → a k ≤ n ∧ f i n < a (k+1) := by
    by_cases h : k ∈ S i
    · obtain ⟨n,hl,hr⟩ := h
      exact ⟨n,fun _ => ⟨hl,hr⟩⟩
    exact ⟨0,fun hk => (h hk).elim⟩
  choose w hw using point
  choose enc hinj using fun k => Countable.exists_injective_nat (Fin (a (k+1)) → Bool)
  let bits (i : ι) (k : ℕ) (j : Fin (a (k+1))) := p i (w i k) j.val
  obtain ⟨v,hv⟩ := h.partialMatches S ha (fun i k => enc k (bits i k))
  have ex (m) : ∃ k, m < a (k+1) := ⟨m,mono.id_le (m+1)⟩
  let block (m) := Nat.find (ex m)
  have inside (m) : m < a (block m + 1) := Nat.find_spec (ex m)
  let readBit (k m : ℕ) := if b : m < a (k+1) then
      Function.invFun (enc k) (v k) ⟨m,b⟩ else false
  refine ⟨fun m => readBit (block m) m,fun i bad => ?_⟩
  obtain ⟨N,hN⟩ := bad
  obtain ⟨k,⟨hk,eq⟩,hn⟩ := infinite_tail_point (hv i) N
  obtain ⟨lower,upper⟩ := hw i k hk
  apply hN (w i k) ((hn.trans (mono.id_le k)).trans lower)
  intro m lo hi
  have ht := hi.trans_lt upper
  have index : block m = k := by
    refine le_antisymm (Nat.find_min' (ex m) ht) (le_of_not_gt fun lt => ?_)
    exact (inside m).not_ge ((mono.monotone (Nat.succ_le_of_lt lt)).trans (lower.trans lo))
  change readBit (block m) m = p i (w i k) m
  change enc k (bits i k) = v k at eq
  rw [index]
  simp only [readBit,dif_pos ht,← eq,Function.leftInverse_invFun (hinj k) (bits i k)]
  rfl

/-- Raghavan, Theorem 18, with arbitrary index types. -/
theorem matches_iff : Matches ι ↔ #ι < covering category := by
  classical
  refine ⟨fun h => lt_of_not_ge fun le => ?_,matches_of_lt⟩
  obtain ⟨A,cover,eq⟩ := minimum_cover category_admissible
  obtain ⟨e⟩ : Nonempty (A ↪ ι) := eq.trans_le le
  have hA : Matches A := by
    intro u
    obtain ⟨v,hv⟩ := h (Function.extend e u 0)
    exact ⟨v,fun i => by simpa only [e.injective.extend_apply] using hv (e i)⟩
  choose p f sub using fun i : A => category_basis (cover.1 _ i.property)
  obtain ⟨x,hx⟩ := escape_patterns hA p f
  obtain ⟨a,ha,hxa⟩ := show x ∈ ⋃₀ A by rw [cover.2]; exact mem_univ _
  exact hx ⟨a,ha⟩ (sub ⟨a,ha⟩ hxa)

theorem partialMatches_iff : PartialMatches ι ↔ #ι < covering category := by
  refine ⟨fun h => matches_iff.mp ?_,fun lt => (matches_of_lt lt).partialMatches⟩
  intro u
  obtain ⟨v,hv⟩ := h (fun _ => univ) (fun _ => infinite_univ) u
  refine ⟨v,fun i => ?_⟩
  apply (hv i).mono
  exact fun _ h => h.2

/-- This uses domination for the relation ED, **not** the least size
of a maximal eventually different family. -/
theorem dominating_ED : Relational.dominating ED = covering category := by
  classical
  have ex : ∃ D, Relational.Dominates ED D :=
    ⟨univ,fun f => ⟨fun n => f n + 1,mem_univ _,finite_empty.subset
      fun n hn => ((Nat.ne_of_lt (Nat.lt_succ_self _)) hn).elim⟩⟩
  obtain ⟨D,hD,e⟩ := minimumSize_attained ex
  apply le_antisymm
  · obtain ⟨A,_,eq⟩ := minimum_cover category_admissible
    have fail : ¬ Matches A := mt matches_iff.mp (not_lt.mpr eq.ge)
    unfold Matches at fail
    push Not at fail
    obtain ⟨u,hu⟩ := fail
    have dom : Relational.Dominates ED (range u) := by
      intro f
      obtain ⟨i,hi⟩ := hu f
      exact ⟨u i,mem_range_self i,ED.symm (by simpa [ED] using hi)⟩
    exact (minimumSize_le dom).trans (mk_range_le.trans_eq eq)
  by_contra! bad
  obtain ⟨g,hg⟩ := matches_of_lt (e.trans_lt bad) (fun f : D => f.val)
  obtain ⟨f,hf,fin⟩ := hD g
  exact hg ⟨f,hf⟩ (ED.symm fin)

/-- Raghavan, Definition 19. The equality matters: the repository's
`NatSlalom` by itself only imposes an upper bound on the widths. -/
abbrev Wide := {S : NatSlalom (fun n => 2^n) // ∀ n, (S.val n).card = 2^n}

/-- Raghavan, Theorem 20. Padding the first coordinate with distinct
tags gives the exact required widths; forget the tags on a match. -/
theorem wide_iff :
    (∀ S : ι → Wide, ∃ h, ∀ i, Hits h (S i).val) ↔ #ι < covering category := by
  classical
  rw [← matches_iff]
  constructor
  · intro hw u
    let t (i : ι) (n : ℕ) := (Finset.range (2^n)).image (Nat.pair (u i n))
    have card (i n) : (t i n).card = 2^n := by
      have hinj : Function.Injective (Nat.pair (u i n)) :=
        fun _ _ he => (Nat.pair_eq_pair.mp he).2
      unfold t
      rw [Finset.card_image_of_injective _ hinj,Finset.card_range]
    let S : ι → Wide := fun i => ⟨⟨t i,fun n => (card i n).le⟩,card i⟩
    obtain ⟨v,hv⟩ := hw S
    refine ⟨fun n => (v n).unpair.1,fun i => ?_⟩
    apply (show {n | v n ∈ t i n}.Infinite from hv i).mono
    intro n hn
    change v n ∈ (Finset.range (2^n)).image (Nat.pair (u i n)) at hn
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hn
    change u i n = (v n).unpair.1
    rw [← eq,Nat.unpair_pair]
  intro h S
  have point (i n) : ∃ k, k ∈ (S i).val.val n :=
    Finset.card_pos.mp ((pow_pos (by decide : 0 < (2 : ℕ)) n).trans_eq ((S i).property n).symm)
  choose u hu using point
  obtain ⟨v,hv⟩ := h u
  refine ⟨v,fun i => (hv i).mono fun n hn => ?_⟩
  change v n ∈ (S i).val.val n
  rw [← (show u i n = v n from hn)]
  exact hu i n

end InfinitaryCombinatorics.MADTheory.EDCategory
