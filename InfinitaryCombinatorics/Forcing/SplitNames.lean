import InfinitaryCombinatorics.Forcing.Splitting
import InfinitaryCombinatorics.Forcing.BaireNames

/-! Diagonalization against countably many subset names in a complete
Boolean algebra. The side chosen at each step can itself be undecided. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B]

noncomputable def infiniteValue (v : ℕ → B) : B := ⨅ k : ℕ, ⨆ n ≥ k, v n

noncomputable def splits (v s : ℕ → B) : B :=
  infiniteValue (fun n => v n ⊓ s n) ⊓ infiniteValue (fun n => v n ⊓ (s n)ᶜ)

theorem infiniteValue_iff {v : ℕ → B} : infiniteValue v = ⊤ ↔ InfiniteName v :=
  ⟨fun h k => top_unique (h.ge.trans (iInf_le _ k)),fun h =>
    top_unique (le_iInf fun k => (h k).ge)⟩

theorem infiniteValue_union (v w : ℕ → B) :
    infiniteValue (fun n => v n ⊔ w n) = infiniteValue v ⊔ infiniteValue w := by
  have dec (x : ℕ → B) : Antitone (fun k : ℕ => ⨆ n ≥ k, x n) :=
    fun _ _ l => iSup_le fun n => iSup_le fun hn =>
      le_iSup_of_le n (le_iSup_of_le (l.trans hn) le_rfl)
  unfold infiniteValue
  rw [← iInf_sup_of_antitone (dec v) (dec w)]
  exact iInf_congr fun k => by simp only [iSup_sup_eq]

/-- Keep the intersection when infinite, and otherwise its relative complement. -/
theorem choose_side {v : ℕ → B} (hv : InfiniteName v) (s : ℕ → B) :
    ∃ w : ℕ → B, InfiniteName w ∧ w ≤ v ∧ ∃ b : B,
      (∀ n, b ⊓ w n ≤ s n) ∧ (∀ n, bᶜ ⊓ w n ≤ (s n)ᶜ) := by
  let l n := v n ⊓ s n
  let r n := v n ⊓ (s n)ᶜ
  let b := infiniteValue l
  let w n := (b ⊓ l n) ⊔ (bᶜ ⊓ r n)
  have cover : b ⊔ infiniteValue r = ⊤ := by
    rw [show b = infiniteValue l from rfl,← infiniteValue_union]
    simpa only [l,r,sup_inf_inf_compl] using infiniteValue_iff.mpr hv
  have side : bᶜ ≤ infiniteValue r := by
    calc
      bᶜ = bᶜ ⊓ (b ⊔ infiniteValue r) := by rw [cover,inf_top_eq]
      _ ≤ infiniteValue r := by simp [inf_sup_left]
  refine ⟨w,fun k => top_unique ?_,fun n =>
    sup_le (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_left),b,?_,?_⟩
  · have aux (a : B) (t : ℕ → B) (h : a ≤ infiniteValue t) (inc : ∀ n, a ⊓ t n ≤ w n) :
        a ≤ ⨆ n ≥ k, w n := by
      have u : a ≤ ⨆ n ≥ k, t n := h.trans (iInf_le _ k)
      calc
        a = a ⊓ (⨆ n ≥ k, t n) := (inf_eq_left.mpr u).symm
        _ ≤ _ := by
          rw [inf_iSup₂_eq]
          exact iSup_mono fun n => iSup_mono fun _ => inc n
    exact sup_compl_eq_top.symm.le.trans (sup_le (aux b l le_rfl (fun _ => le_sup_left))
      (aux bᶜ r side (fun _ => le_sup_right)))
  · intro n
    simp [w,l,inf_sup_left,← inf_assoc]
  · intro n
    simp [w,r,inf_sup_left,← inf_assoc]

theorem infiniteValue_mono {v w : ℕ → B} (h : v ≤ w) :
    infiniteValue v ≤ infiniteValue w :=
  iInf_mono fun _ => iSup_mono fun n => iSup_mono fun _ => h n

theorem splits_mono {v w : ℕ → B} (h : v ≤ w) (s : ℕ → B) : splits v s ≤ splits w s :=
  inf_le_inf (infiniteValue_mono (fun n => inf_le_inf_right _ (h n)))
    (infiniteValue_mono (fun n => inf_le_inf_right _ (h n)))

theorem refine_unsplit {v : ℕ → B} (hv : InfiniteName v) (s : ℕ → B) :
    ∃ w, InfiniteName w ∧ w ≤ v ∧ splits w s = ⊥ := by
  obtain ⟨w,hw,l,b,first,second⟩ := choose_side hv s
  have bound (a : B) (t : ℕ → B) (h : ∀ n, a ⊓ w n ≤ (t n)ᶜ) :
      infiniteValue (fun n => w n ⊓ t n) ≤ aᶜ := by
    refine (iInf_le _ 0).trans (iSup_le fun n => iSup_le fun _ =>
      le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr ?_))
    rw [← inf_assoc]
    exact (le_compl_iff_disjoint_right.mp (h n)).eq_bot
  refine ⟨w,hw,l,bot_unique ?_⟩
  have left := bound bᶜ s second
  have right := bound b (fun n => (s n)ᶜ) (by simpa using first)
  rw [compl_compl] at left
  exact (inf_le_inf left right).trans inf_compl_eq_bot.le

private theorem thin {t : ℕ → B} (h : Pairwise fun m n => Disjoint (t m) (t n)) :
    infiniteValue t = ⊥ := by
  let a := infiniteValue t
  have zero (n) : a ⊓ t n = ⊥ := by
    apply bot_unique
    refine (inf_le_inf_right _ (show a ≤ ⨆ m ≥ n+1, t m from iInf_le _ _)).trans ?_
    rw [iSup_inf_eq]
    refine iSup_le fun m => ?_
    rw [iSup_inf_eq]
    exact iSup_le fun nm => (h (Nat.ne_of_gt nm)).eq_bot.le
  apply bot_unique
  have u : a ≤ ⨆ n, t n := (iInf_le _ 0).trans (iSup_le fun n => iSup_le fun _ => le_iSup t n)
  calc
    a = a ⊓ (⨆ n, t n) := (inf_eq_left.mpr u).symm
    _ ≤ ⊥ := by rw [inf_iSup_eq]; exact iSup_le fun n => (zero n).le

private theorem thin_union {t : ℕ → B} (h : Pairwise fun m n => Disjoint (t m) (t n))
    (w s : ℕ → B) : splits (fun n => t n ⊔ w n) s = splits w s := by
  have aux (r : ℕ → B) :
      infiniteValue (fun n => (t n ⊔ w n) ⊓ r n) = infiniteValue (fun n => w n ⊓ r n) := by
    simp only [inf_sup_right]
    rw [infiniteValue_union,thin (t := fun n => t n ⊓ r n)
      (fun _ _ ne => (h ne).mono inf_le_left inf_le_left),bot_sup_eq]
  exact congrArg₂ (· ⊓ ·) (aux s) (aux fun n => (s n)ᶜ)

/-- Select one point at each successive stage. Deleting finitely many
stages leaves the Boolean value of splitting unchanged. -/
theorem unsplit_diagonal (s : ℕ → ℕ → B) : ∃ v, InfiniteName v ∧ ∀ i, splits v (s i) = ⊥ := by
  classical
  let A := {v : ℕ → B // InfiniteName v}
  have step (i : ℕ) (v : A) : ∃ w : A, w.val ≤ v.val ∧ splits w.val (s i) = ⊥ := by
    obtain ⟨w,hw,l,e⟩ := refine_unsplit v.property (s i)
    exact ⟨⟨w,hw⟩,l,e⟩
  choose stepFn hstepFn using step
  let start : A := ⟨fun _ => ⊤,fun k => top_unique
    (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))⟩
  let seq (k : ℕ) : A := Nat.rec start stepFn k
  have dec : Antitone (fun n => (seq n).val) :=
    antitone_nat_of_succ_le (fun n => (hstepFn n (seq n)).1)
  let cut (k n : ℕ) := ⨆ _ : k ≤ n, (seq k).val n
  let t (k : ℕ) := disjointed (cut k)
  let tail (k n : ℕ) := ⨆ i ≥ k, t i n
  have total (k) : (⨆ n, t k n) = ⊤ :=
    (iSup_disjointed (cut k)).trans ((seq k).property k)
  have side (k) : tail k ≤ (seq k).val := by
    intro n
    refine iSup_le fun i => iSup_le fun l => (disjointed_le _ _).trans ?_
    exact iSup_le fun _ => dec l n
  refine ⟨tail 0,fun k => top_unique ?_,fun i => ?_⟩
  · refine (total k).ge.trans (iSup_le fun n => ?_)
    by_cases l : k ≤ n
    · exact le_iSup_of_le n (le_iSup_of_le l (le_iSup_of_le k
        (le_iSup_of_le (Nat.zero_le _) le_rfl)))
    exact (disjointed_le (cut k) n).trans (iSup_le fun h => (l h).elim)
  · have eq (k) : splits (tail 0) (s i) = splits (tail k) (s i) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have e : tail k = fun n => t k n ⊔ tail (k+1) n := by
          funext n
          apply le_antisymm
          · refine iSup_le fun j => iSup_le fun l => ?_
            rcases l.eq_or_lt with rfl | lt
            · exact le_sup_left
            · exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le lt le_rfl))
          · exact sup_le (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))
              (iSup_le fun j => iSup_le fun l => le_iSup_of_le j
                (le_iSup_of_le (Nat.le_of_succ_le l) le_rfl))
        rw [ih,e]
        exact thin_union (disjoint_disjointed (cut k)) _ _
    exact (eq (i+1)).trans (bot_unique ((splits_mono (side (i+1)) (s i)).trans_eq
      (hstepFn i (seq i)).2))

theorem small_unsplit {J : Type} (small : #J < ℵ₁) (s : J → ℕ → B) :
    ∃ v, InfiniteName v ∧ ∀ j, splits v (s j) = ⊥ := by
  haveI : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨fun _ => ⊤,fun k => top_unique
      (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl)),isEmptyElim⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat J
  obtain ⟨v,hv,miss⟩ := unsplit_diagonal (fun i => s (f i))
  refine ⟨v,hv,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := hf j
  exact miss i

/-- Reserve one fresh point per task, alternating the requested sides.
The occupied set at a finite stage has Boolean limsup zero. -/
theorem countable_split {J : Type} [Countable J] (v : J → ℕ → B)
    (hv : ∀ j, InfiniteName (v j)) : ∃ s, ∀ j, splits (v j) s = ⊤ := by
  classical
  rcases isEmpty_or_nonempty J with h | h
  · exact ⟨fun _ => ⊥,isEmptyElim⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (J × Bool)
  let job (k : ℕ) := e k.unpair.1
  let A := {w : ℕ → B // infiniteValue w = ⊥}
  let avail (k : ℕ) (w : A) (n : ℕ) := ⨆ _ : k ≤ n, v (job k).1 n ⊓ (w.val n)ᶜ
  let pick (k : ℕ) (w : A) := disjointed (avail k w)
  have total (k) (w : A) : (⨆ n, pick k w n) = ⊤ := by
    refine (iSup_disjointed (avail k w)).trans ?_
    let r n := v (job k).1 n ⊓ (w.val n)ᶜ
    have good : InfiniteName r := by
      apply infiniteValue_iff.mp
      apply top_unique
      have l : v (job k).1 ≤ fun n => w.val n ⊔ r n := by
        intro n
        simp [r,sup_inf_left]
      have u := (infiniteValue_iff.mpr (hv _)).ge.trans (infiniteValue_mono l)
      rwa [infiniteValue_union,w.property,bot_sup_eq] at u
    exact good k
  let step (k : ℕ) (w : A) : A := ⟨fun n => w.val n ⊔ pick k w n,by
    rw [infiniteValue_union,w.property,thin (disjoint_disjointed (avail k w)),bot_sup_eq]⟩
  let seq (k : ℕ) : A := Nat.rec ⟨fun _ => ⊥,by simp [infiniteValue]⟩ step k
  let t k := pick k (seq k)
  have inc : Monotone (fun k => (seq k).val) :=
    monotone_nat_of_le_succ fun _ _ => le_sup_left
  have dis (k l n : ℕ) (lt : k < l) : Disjoint (t k n) (t l n) := by
    have a : t k n ≤ (seq l).val n := le_sup_right.trans (inc lt n)
    have b : t l n ≤ ((seq l).val n)ᶜ :=
      (disjointed_le (avail l (seq l)) n).trans (iSup_le fun _ => inf_le_right)
    exact (le_compl_iff_disjoint_right.mp b).symm.mono_left a
  let side (b : Bool) (n : ℕ) := ⨆ k, ⨆ _ : (job k).2 = b, t k n
  have neg (n) : side false n ≤ (side true n)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    simp only [side,iSup_disjoint_iff,disjoint_iSup_iff]
    intro k hk l hl
    rcases lt_trichotomy k l with hlt|rfl|hlt
    · exact (dis k l n hlt).symm
    · simp [hk] at hl
    · exact dis l k n hlt
  have hits (j : J) (b : Bool) : InfiniteName (fun n => v j n ⊓ side b n) := by
    obtain ⟨i,hi⟩ := he (j,b)
    intro m
    let k := Nat.pair i m
    have eq : job k = (j,b) := by simp [job,k,hi]
    refine top_unique ((total k (seq k)).ge.trans (iSup_le fun n => ?_))
    by_cases l : k ≤ n
    · refine le_iSup_of_le n (le_iSup_of_le ((Nat.right_le_pair i m).trans l)
        (le_inf ?_ (le_iSup_of_le k (le_iSup_of_le (show (job k).2 = b by rw [eq]) le_rfl))))
      refine (disjointed_le (avail k (seq k)) n).trans (iSup_le fun _ => ?_)
      rw [eq]
      exact inf_le_left
    exact (disjointed_le (avail k (seq k)) n).trans (iSup_le fun h => (l h).elim)
  refine ⟨side true,fun j => top_unique (le_inf (infiniteValue_iff.mpr (hits j true)).ge ?_)⟩
  exact (infiniteValue_iff.mpr (hits j false)).ge.trans
    (infiniteValue_mono fun n => inf_le_inf_left _ (neg n))
end InfinitaryCombinatorics.Forcing
