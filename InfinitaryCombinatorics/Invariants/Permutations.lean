import InfinitaryCombinatorics.Invariants.Slaloms
import Mathlib.Order.Zorn

/-! Eventually different permutations. A sparse injection above the
bounds is turned into an involution by alternating along its rays. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal MADTheory

/-- The injection always moves to the right. Match each unpaired
integer to its image. No integer can be matched twice. -/
theorem sparse_involution (g : ℕ → ℕ) :
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧ ∀ i, g i < p i ∨ g (p i) < i := by
  classical
  let a : ℕ → ℕ := Nat.rec (g 0 + 1) (fun i x => max x (g (i+1)) + 1)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_succ_of_le (le_max_left _ _)
  have hg (i) : g i < a i := by
    cases i with
    | zero => exact Nat.lt_succ_self _
    | succ i => exact Nat.lt_succ_of_le (le_max_right _ _)
  have hl (i) : i < a i := by
    induction i with
    | zero => exact (Nat.zero_le _).trans_lt (hg 0)
    | succ i ih => exact Nat.succ_lt_succ_iff.mpr (ih.trans_le (le_max_left _ _))
  let left : ℕ → Prop := wellFounded_lt.fix fun i v => ∀ j, ∀ h : j < i, a j = i → ¬ v j h
  have rule (i) : left i = (∀ j, ∀ _ : j < i, a j = i → ¬ left j) :=
    WellFounded.fix_eq _ _ _
  let p (i) := if left i then a i else Function.invFun a i
  have pair (i) (hi : left i) : p i = a i ∧ p (a i) = i := by
    have hn : ¬ left (a i) := by
      intro h
      rw [rule] at h
      exact h i (hl i) rfl hi
    exact ⟨if_pos hi,by unfold p; rw [if_neg hn]; exact Function.leftInverse_invFun ha.injective i⟩
  have step (i) : p (p i) = i ∧ (g i < p i ∨ g (p i) < i) := by
    by_cases hi : left i
    · rw [(pair _ hi).1]
      exact ⟨(pair _ hi).2,Or.inl (hg i)⟩
    · rw [rule] at hi
      push Not at hi
      obtain ⟨j,_,rfl,hj⟩ := hi
      rw [(pair j hj).2]
      exact ⟨(pair j hj).1,Or.inr (hg j)⟩
  have h : Function.Involutive p := fun i => (step i).1
  exact ⟨⟨p,p,h,h⟩,h,fun i => (step i).2⟩

def PermED (A : Set (Equiv.Perm ℕ)) := A.Pairwise (fun p q => ED p q)

noncomputable def permutationNumber := minimumSize (Maximal PermED)

theorem small_perm_escape {A : Set (Equiv.Perm ℕ)} (ha : #A < boundingNumber) :
    ∃ p : Equiv.Perm ℕ, Function.Involutive p ∧ ∀ q ∈ A, ED p q := by
  have bound (f : Equiv.Perm ℕ → ℕ → ℕ) :
      ∃ g, ∀ q ∈ A, EventuallyLE (f q) g := by
    have h : ∃ g, ∀ y ∈ f '' A, EventuallyLE y g := by
      by_contra hn
      exact ha.not_ge ((show boundingNumber ≤ #(f '' A) from
        csInf_le' ⟨f '' A,hn,rfl⟩).trans mk_image_le)
    obtain ⟨g,hg⟩ := h
    exact ⟨g,fun _ hm => hg _ (mem_image_of_mem _ hm)⟩
  obtain ⟨f,hf⟩ := bound (fun q => q)
  obtain ⟨g,hg⟩ := bound (fun q => q.symm)
  obtain ⟨p,hp,he⟩ := sparse_involution (fun i => max (f i) (g i))
  refine ⟨p,hp,fun q hq => ?_⟩
  obtain ⟨n,hn⟩ := hf q hq
  obtain ⟨m,hm⟩ := hg q hq
  apply ((finite_lt_nat n).union ((finite_lt_nat m).image p)).subset
  intro i hi
  change p i = q i at hi
  rcases he i with h|h
  · exact Or.inl (lt_of_not_ge fun l =>
      h.not_ge (hi.trans_le ((hn i l).trans (le_max_left _ _))))
  · refine Or.inr ⟨p i,?_,hp i⟩
    change p i < m
    refine lt_of_not_ge fun l => ?_
    have eq : i = q.symm (p i) := by rw [hi,q.symm_apply_apply]
    exact h.not_ge (eq.trans_le ((hm _ l).trans (le_max_right _ _)))

theorem maximal_perm_extension {A} (ha : PermED A) : ∃ B, A ⊆ B ∧ Maximal PermED B := by
  apply zorn_subset_nonempty {B | PermED B} _ A ha
  intro c hc hchain _
  refine ⟨⋃₀ c,?_,fun _ h => subset_sUnion_of_mem h⟩
  rintro p ⟨B,hB,hp⟩ q ⟨D,hD,hq⟩ he
  obtain ⟨F,hF,hBF,hDF⟩ := hchain.directedOn B hB D hD
  exact (hc hF : PermED F) (hBF hp) (hDF hq) he

theorem permutation_bounds : boundingNumber ≤ permutationNumber ∧ permutationNumber ≤ 𝔠 := by
  obtain ⟨A,_,ha⟩ := maximal_perm_extension (A := ∅) (by simp [PermED])
  obtain ⟨B,hb,e⟩ := minimumSize_attained ⟨_,ha⟩
  constructor
  · rw [permutationNumber,← e]
    by_contra! h
    obtain ⟨p,_,hp⟩ := small_perm_escape h
    have h' : PermED (insert p B) := by
      rintro x (rfl|hx) y (rfl|hy) hn
      · exact (hn rfl).elim
      · exact hp _ hy
      · exact (hp _ hx).symm
      · exact hb.1 hx hy hn
    exact (hp p (hb.2 h' (subset_insert _ _) (mem_insert _ _))).ne rfl
  · have hi : #(Equiv.Perm ℕ) ≤ #(ℕ → ℕ) :=
      ⟨⟨fun q => q,fun _ _ h => Equiv.ext (congrFun h)⟩⟩
    rw [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0] at hi
    exact (minimumSize_le ha).trans ((mk_set_le A).trans hi)

end InfinitaryCombinatorics.Invariants
