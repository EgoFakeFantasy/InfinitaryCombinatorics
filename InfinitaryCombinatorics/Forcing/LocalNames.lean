import InfinitaryCombinatorics.Forcing.MasterReading
import InfinitaryCombinatorics.Forcing.Counting
import InfinitaryCombinatorics.Forcing.OrderProjection

/-! Count real names locally. A single master condition turns a
countable trace of deciding conditions into a simultaneous reading.
The number of all Boolean names need not be bounded by the continuum. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {P X I : Type} [Preorder P]

def LocalCover (encode : X → I → Completion P) (D : X → Prop) (κ : Cardinal) : Prop :=
  ∃ F : Set X, #F ≤ κ ∧ (∀ x ∈ F, D x) ∧ ∀ x, D x → ∀ p : P,
    ∃ q ≤ p, ∃ y ∈ F, ∀ i, cone q ⊓ encode x i = cone q ⊓ encode y i

private theorem trace_bits [Countable I] (proper : ProperOnClub P)
    (v : I → Completion P) (p : P) :
    ∃ q ≤ p, ∃ e : ℕ → P, ∃ t : Set (I × ℕ),
      ∀ i, cone q ⊓ v i = cone q ⊓ ⨆ n, ⨆ _ : (i,n) ∈ t, cone (e n) := by
  let U (i : I) := {r : P | cone r ≤ v i ∨ cone r ≤ (v i)ᶜ}
  have dense (i) : DenseInOrder (U i) := by
    intro r
    by_cases h : cone r ⊓ v i = ⊥
    · exact ⟨r,le_rfl,Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h))⟩
    obtain ⟨_,⟨s,rfl⟩,l⟩ := cone_dense.2 _ h
    have c : Compatible s r := cone_compat.mp fun e =>
      cone_pos s (bot_unique ((le_inf le_rfl (l.trans inf_le_left)).trans_eq e))
    obtain ⟨a,as',ar⟩ := c
    exact ⟨a,ar,Or.inl ((cone_mono as').trans (l.trans inf_le_right))⟩
  obtain ⟨C,club,get⟩ := proper
  obtain ⟨M,E,pm,de,c⟩ := club.2.1 {p} (countable_singleton _) (range U) (countable_range _)
  obtain ⟨q,qp,master⟩ := get M E c p (pm rfl)
  obtain ⟨e,eq⟩ := (club.1 M E c).1.exists_eq_range ⟨p,pm rfl⟩
  refine ⟨q,qp,e,{z | cone (e z.2) ≤ v z.1},fun i => le_antisymm
    (le_inf inf_le_left ?_) (inf_le_inf_left _ (iSup_le fun n => iSup_le fun h => h))⟩
  refine (inf_le_inf_right _ (master.cover (de (mem_range_self i)) (dense i))).trans ?_
  rw [iSup_inf_eq]
  refine iSup_le fun r => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hr => ?_
  rcases hr.1 with l|l
  · have he : r ∈ range e := eq ▸ hr.2
    obtain ⟨n,rfl⟩ := he
    exact le_iSup_of_le n (le_iSup_of_le l inf_le_left)
  exact ((inf_le_inf_right _ l).trans compl_inf_eq_bot.le).trans bot_le

theorem ProperOnClub.localCover [Countable I] (proper : ProperOnClub P)
    (size : #P ≤ 𝔠) (encode : X → I → Completion P) (D : X → Prop) :
    LocalCover encode D 𝔠 := by
  let T := P × (ℕ → P) × Set (I × ℕ)
  have count : #(Set (I × ℕ)) ≤ 𝔠 := by
    rw [mk_set,← two_power_aleph0]
    exact power_le_power_left two_ne_zero (mk_le_aleph0_iff.mpr inferInstance)
  have times : ∀ a b : Cardinal, a ≤ 𝔠 → b ≤ 𝔠 → a*b ≤ 𝔠 :=
    fun _ _ h k => (mul_le_mul' h k).trans_eq (mul_eq_self aleph0_le_continuum)
  have small : #T ≤ 𝔠 := by
    simp only [T,mk_prod,lift_id]
    exact times _ _ size (times _ _ (count_sequences size continuum_power_aleph0) count)
  let R (z : T) (x : X) := ∀ i, cone z.1 ⊓ encode x i =
    cone z.1 ⊓ ⨆ n, ⨆ _ : (i,n) ∈ z.2.2, cone (z.2.1 n)
  let S := {z : T | ∃ x, D x ∧ R z x}
  choose f valid hit using fun z : S => z.property
  refine ⟨range f,mk_range_le.trans ((mk_set_le _).trans small),
    forall_mem_range.mpr valid,fun x hx p => ?_⟩
  obtain ⟨q,l,e,t,a⟩ := trace_bits proper (encode x) p
  let z : S := ⟨(q,e,t),x,hx,a⟩
  exact ⟨q,l,f z,mem_range_self z,fun i => (a i).trans (hit z i).symm⟩

end InfinitaryCombinatorics.Forcing
