import InfinitaryCombinatorics.Forcing.CohenBounding

/-! A bounded Cohen name escapes each ground slalom of the prescribed
width. The coordinate n has h(n)+1 options. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {D E : ℕ → Type}

noncomputable def mapName (f : ∀ n, D n → E n) (v : ∀ n, D n → B)
    (n : ℕ) (b : E n) := event (v n) (fun a => f n a = b)

theorem le_mapName (f : ∀ n, D n → E n) (v : ∀ n, D n → B) (n) (a : D n) :
    v n a ≤ mapName f v n (f n a) := le_iSup_of_le a (le_iSup_of_le rfl le_rfl)

theorem PartitionName.map {v : ∀ n, D n → B} (hv : PartitionName v)
    (f : ∀ n, D n → E n) : PartitionName (mapName f v) := by
  refine ⟨fun n => top_unique ((hv.1 n).ge.trans (iSup_le fun a =>
    le_iSup_of_le (f n a) (le_mapName f v n a))),fun n a b ne => ?_⟩
  by_contra pos
  obtain ⟨x,hx⟩ := hv.possible pos n
  have ha := event_of_compatible (T := fun t => f n t = a) hv hx inf_le_left
  have hb := event_of_compatible (T := fun t => f n t = b) hv hx inf_le_right
  exact ne (ha.symm.trans hb)

namespace Cohen

theorem not_laverAt (I : Type) [Nonempty I] (h : ℕ → ℕ) :
    ¬ LaverAt (Algebra I) h := by
  intro lav
  obtain ⟨i⟩ := ‹Nonempty I›
  let f (n a : ℕ) := min a (h n)
  let v := mapName f (row i)
  have hv := (row_name i).map f
  have bound (n) : ⊤ ≤ belowAt v n (h n) := by
    refine ((row_name i).1 n).ge.trans (iSup_le fun a => ?_)
    exact le_iSup_of_le (f n a) (le_iSup_of_le (min_le_right _ _) (le_mapName f (row i) n a))
  obtain ⟨q,_,pos,s,catchAll⟩ := lav v hv ⊤ top_ne_bot h bound
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ pos
  obtain ⟨n,_,_,fresh⟩ := fresh_tail p i infinite_univ 0
  have sub : Finset.range (h n + 1) ⊆ s.val n := by
    intro a ha
    obtain ⟨r,rp,hr⟩ := add fresh a
    have m : f n a = a := min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    have u : cone r ≤ v n a := (decides hr).trans ((le_mapName f (row i) n a).trans_eq
      (congrArg (v n) m))
    have nz : cone r ⊓ v n a ≠ ⊥ := fun eq =>
      cone_pos r (bot_unique ((le_inf le_rfl u).trans_eq eq))
    exact event_of_compatible (T := (· ∈ s.val n)) hv nz
      ((cone_mono rp).trans (l.trans (catchAll n)))
  have bad := (Finset.card_le_card sub).trans (s.property n)
  rw [Finset.card_range] at bad
  exact Nat.not_succ_le_self _ bad

theorem not_laver (I : Type) [Nonempty I] : ¬ LaverProperty (Algebra I) :=
  fun h => not_laverAt I Nat.succ (h _ Nat.succ_pos
    (Filter.tendsto_atTop_mono (fun n => Nat.le_succ n) Filter.tendsto_id))

end Cohen

end InfinitaryCombinatorics.Forcing
