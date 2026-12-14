import InfinitaryCombinatorics.Forcing.SmallProper
import InfinitaryCombinatorics.Forcing.SplitNames

/-! Reaping and both splitting numbers after small proper forcing. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal


variable {P : Type} [Preorder P] {B : Type} [CompleteBooleanAlgebra B]

theorem AgreeOn.splitting {p : B} {v w s t : ℕ → B}
    (a : ∀ i, AgreeOn p (v i) (w i)) (b : ∀ i, AgreeOn p (s i) (t i)) :
    AgreeOn p (splits v s) (splits w t) := by
  unfold splits infiniteValue
  exact (AgreeOn.meet fun _ => AgreeOn.join fun n => AgreeOn.join fun _ =>
    (a n).inf (b n)).inf (AgreeOn.meet fun _ => AgreeOn.join fun n =>
      AgreeOn.join fun _ => (a n).inf (b n).compl)

def SplittingValues (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ ∧
  DominatingValue InfiniteName (fun _ => True) (splits (B := B)) κ ∧
  DominatingValue (fun v : ℕ → ℕ → B => ∀ n, InfiniteName (v n)) (fun _ => True)
    (fun v s => ⨅ n, splits (v n) s) κ

set_option maxHeartbeats 600000 in
theorem ProperOnClub.splitting_ch (proper : ProperOnClub P) (size : #P ≤ 𝔠)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : SplittingValues (Completion P) ℵ₁ := by
  have l := proper.localCover size (fun x : ℕ → Completion P => x) InfiniteName
  have r := proper.localCover size (fun x : ℕ → Completion P => x) (fun _ => True)
  have a := proper.localCover size (fun (v : ℕ → ℕ → Completion P) (j : ℕ × ℕ) => v j.1 j.2)
    (fun v => ∀ n, InfiniteName (v n))
  rw [ch] at l r a
  have pair := local_values (R := splits) l r
    (fun p v w s t => AgreeOn.splitting (p := cone p) (v := v) (w := w) (s := s) (t := t)) (by
      intro J small f hf
      haveI := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
      obtain ⟨s,hs⟩ := countable_split f hf
      exact ⟨s,trivial,hs⟩) (fun _ small f _ => small_unsplit small f)
  refine ⟨pair.1,pair.2,(local_values (R := fun (v : ℕ → ℕ → Completion P) s => ⨅ n, splits (v n) s) a r ?_ ?_ ?_).2⟩
  · exact fun p v w s t h g => AgreeOn.meet fun n =>
      AgreeOn.splitting (p := cone p) (v := v n) (w := w n) (s := s) (t := t) (fun i => h (n,i)) g
  · intro J small f hf
    haveI := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
    obtain ⟨s,hs⟩ := countable_split (fun j : J × ℕ => f j.1 j.2) (fun j => hf _ _)
    exact ⟨s,trivial,fun j => top_unique (le_iInf fun i => (hs (j,i)).ge)⟩
  intro J small f _
  obtain ⟨v,hv,h⟩ := small_unsplit small f
  exact ⟨fun _ => v,fun _ => hv,fun j => bot_unique ((iInf_le _ 0).trans_eq (h j))⟩

end InfinitaryCombinatorics.Forcing
