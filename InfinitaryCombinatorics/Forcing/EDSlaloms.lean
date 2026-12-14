import InfinitaryCombinatorics.Forcing.SlalomTransfer

/-! Packing in the ground system and in a forcing extension. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace SlalomBlocks
open Localization
variable {B : Type} [CompleteBooleanAlgebra B] {h : ℕ → ℕ}

def rows (s : NatSlalom h) (n) : NatSlot h n := ⟨s.val n,s.property n⟩

noncomputable def listDigits (s : ∀ n, NatSlot h n) (k : ℕ) :=
  assign h k.unpair.1 (s k.unpair.1) k.unpair.2

theorem challenge_ground (s : ∀ n, NatSlot h n) :
    challenge h (checkName B s) = checkName B (listDigits s) := by
  classical
  funext k a
  by_cases e : listDigits s k = a
  · rw [show checkName B (listDigits s) k a = ⊤ by simp [checkName,e]]
    exact top_unique (le_iSup_of_le (s k.unpair.1) (le_iSup_of_le e (by simp [checkName])))
  rw [show checkName B (listDigits s) k a = ⊥ by simp [checkName,e]]
  refine iSup_eq_bot.mpr fun t => iSup_eq_bot.mpr fun eq => ?_
  have diff : s k.unpair.1 ≠ t := by
    rintro rfl
    exact e eq
  simp [checkName,diff]

theorem avoids_ground {w : ℕ → ℕ → B} (hw : PartitionName w)
    (ed : ∀ f : ℕ → ℕ, tailValue different (checkName B f) w = ⊤)
    (s : ∀ n, NatSlot h n) :
    tailValue (avoided h) (checkName B s) (pack h w) = ⊤ := by
  have test := compare (checkName B s) hw
  rw [challenge_ground,ed] at test
  exact top_unique test

noncomputable def tupleCode (h : ℕ → ℕ) (y : ℕ → ℕ) (n : ℕ) :=
  code (h n) (fun j => y (Nat.pair n j.val))

theorem pack_ground (h : ℕ → ℕ) (y : ℕ → ℕ) :
    pack h (checkName B y) = checkName B (tupleCode h y) := by
  classical
  funext n a
  by_cases e : tupleCode h y n = a
  · rw [show checkName B (tupleCode h y) n a = ⊤ by simp [checkName,e]]
    exact top_unique (le_iSup_of_le (fun j => y (Nat.pair n j.val))
      (le_iSup_of_le e (le_iInf fun j => by simp [checkName])))
  rw [show checkName B (tupleCode h y) n a = ⊥ by simp [checkName,e]]
  refine iSup_eq_bot.mpr fun x => iSup_eq_bot.mpr fun eq => ?_
  have diff : (fun j : Fin (h n) => y (Nat.pair n j.val)) ≠ x := by
    rintro rfl
    exact e eq
  obtain ⟨j,hj⟩ := Function.ne_iff.mp diff
  exact bot_unique (iInf_le_of_le j (by simp [checkName,hj]))

theorem equivalent (big : {n | 0 < h n}.Infinite) :
    Relational.Equivalent MADTheory.ED (Avoid (b := fun _ => ℕ) (h := h)) := by
  constructor
  · let e := Nat.nth (fun n => 0 < h n)
    have mono : StrictMono e := Nat.nth_strictMono big
    let s (f : ℕ → ℕ) (n : ℕ) :=
      if 0 < h n then ({f (Function.invFun e n)} : Finset ℕ) else ∅
    have fit (f n) : (s f n).card ≤ h n := by
      unfold s
      split
      · rw [Finset.card_singleton]
        assumption
      exact Nat.zero_le _
    refine ⟨fun f => ⟨s f,fit f⟩,fun g i => g (e i),fun f g ha => ?_⟩
    obtain ⟨k,hk⟩ := avoid_iff.mp ha
    rw [← tail_ed]
    refine ⟨k,fun n hn eq => hk _ (hn.trans (mono.id_le n)) ?_⟩
    have he : 0 < h (e n) := Nat.nth_mem_of_infinite big n
    change g (e n) ∈ s f (e n)
    simp [s,he,Function.leftInverse_invFun mono.injective n,show f n = g (e n) from eq]
  refine ⟨fun s => listDigits (rows s),tupleCode h,fun s y he => ?_⟩
  have test := compare (checkName Prop (rows s)) (check_partition (B := Prop) y)
  rw [challenge_ground,pack_ground] at test
  apply (tail_anti (rows s) _).mp
  apply (tail_check (B := Prop) _ _).mp
  apply top_unique
  rw [← tail_ed] at he
  exact ((tail_check (B := Prop) _ _).mpr he).ge.trans test

end SlalomBlocks

theorem EventuallyDifferent.anti_localizes (h : ℕ → ℕ) :
    ∃ w : ℕ → ℕ → Completion EventuallyDifferent.Poset, PartitionName w ∧
      ∀ s : ∀ n, NatSlot h n, tailValue (avoided h) (checkName _ s) w = ⊤ :=
  ⟨_,SlalomBlocks.packed h EventuallyDifferent.large.free.partition,
    SlalomBlocks.avoids_ground EventuallyDifferent.large.free.partition
      (fun f => (EventuallyDifferent.avoids f).2)⟩


end InfinitaryCombinatorics.Forcing
