import InfinitaryCombinatorics.PCF.TailAddressWindow

/-!
# Select the actual tail addresses first

Only use a fallback on pairs where no single address reads
both the outer site and its assigned inner tail law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
def PanelRequest (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (G : ℕ → Set (Point δ)) (V : Point δ → Ideal (Point δ))
    (j : Point δ) (n : ℕ) (t : Point δ) : Prop :=
  t ∈ G n ∧ RowTest k B n t j ∧ (V j).Eventually (RowTest k B n t)

theorem TailWindow.preference (h : TailWindow k B R i τ G)
    (hf : FinitePacketMap k (R ∩ Iio i) τ B F z) (V : Point δ → Ideal (Point δ)) :
    ∃ y, FinitePacketMap k (R ∩ Iio i) τ B (fun n => F n ∪ G n) y ∧
      ∀ j n, (∃ t, PanelRequest k B G V j n t) → PanelRequest k B G V j n (y j n) := by
  classical
  have hex (j : Point δ) (n : ℕ) : ∃ t, (t = z j n ∨ PanelRequest k B G V j n t) ∧
      ((∃ s, PanelRequest k B G V j n s) → PanelRequest k B G V j n t) := by
    by_cases ha : ∃ t, PanelRequest k B G V j n t
    · obtain ⟨t,ht⟩ := ha
      exact ⟨t,.inr ht,fun _ => ht⟩
    exact ⟨z j n,.inl rfl,fun hb => (ha hb).elim⟩
  choose y hy hy' using hex
  refine ⟨y,⟨fun n => (hf.finite n).union (h.finite n),?_,?_⟩,hy'⟩
  · rintro n t (ht|ht)
    · exact hf.label n t ht
    obtain ⟨hm,hl,ha⟩ := h.labels n t ht
    exact ⟨hm,hl,ha.prefix⟩
  intro j hj hm
  obtain ⟨a,ha⟩ := hf.trace _ hj hm
  refine ⟨a,fun n hn => ?_⟩
  rcases hy j n with he|he
  · rw [he]
    exact ⟨.inl (ha n hn).1,(ha n hn).2⟩
  exact ⟨.inr he.1,he.2.1⟩

end InfinitaryCombinatorics.PCF
