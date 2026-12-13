import InfinitaryCombinatorics.Forcing.Completion
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-! Countable closure gives simultaneous decisions. Closure belongs to
the presentation, so we take lower bounds in P itself. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

def CountablyClosed (P : Type u) [Preorder P] :=
  ∀ f : ℕ → P, Antitone f → ∃ p, ∀ n, p ≤ f n

theorem CountablyClosed.decides {P : Type u} [Preorder P] (closed : CountablyClosed P)
    {D : ℕ → Type u} {v : ∀ n, D n → Completion P} (hv : PartitionName v) (p : P) :
    ∃ q ≤ p, ∃ f : ∀ n, D n, ∀ n, cone q ≤ v n (f n) := by
  have step (n : ℕ) (r : P) : ∃ s ≤ r, ∃ a, cone s ≤ v n a :=
    cone_le_iSup_iff.mp (show cone r ≤ ⨆ a, v n a from le_top.trans (hv.1 n).ge) r le_rfl
  choose refineAt l dec using step
  let seq (n : ℕ) : P := Nat.rec p refineAt n
  have mono : Antitone seq := antitone_nat_of_succ_le (fun n => l n (seq n))
  obtain ⟨q,hq⟩ := closed seq mono
  choose f hf using fun n => dec n (seq n)
  exact ⟨q,hq 0,f,fun n => (cone_mono (hq (n+1))).trans (hf n)⟩

theorem CountablyClosed.sacksAt {P : Type} [Preorder P] (closed : CountablyClosed P)
    {h : ℕ → ℕ} (pos : ∀ n, 0 < h n) : SacksAt (Completion P) h := by
  intro v hv p hp
  obtain ⟨_,⟨r,rfl⟩,l⟩ := cone_dense.2 _ hp
  obtain ⟨q,qr,f,hf⟩ := closed.decides hv r
  refine ⟨_,(cone_mono qr).trans l,cone_pos q,⟨fun n => {f n},?_⟩,fun n => ?_⟩
  · intro n
    rw [Finset.card_singleton]
    exact pos n
  · exact le_iSup_of_le (f n) (le_iSup_of_le (Finset.mem_singleton_self _) (hf n))

theorem CountablyClosed.sacks {P : Type} [Preorder P] (closed : CountablyClosed P) :
    SacksProperty (Completion P) := fun _ h _ => closed.sacksAt h


end InfinitaryCombinatorics.Forcing
