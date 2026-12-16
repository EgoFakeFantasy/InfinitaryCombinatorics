import InfinitaryCombinatorics.PCF.ProfileTests

/-!
# Budget a lower approach to the true cut and all profile tests together
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

def ProfileEvent (k : Point δ → Cardinal.{u}) (i : Point δ) (e : ℕ → Point δ)
    (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u}) (A : Point δ × ℕ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (n : ℕ) (l : Point δ) : Prop :=
  ∀ m ≤ n, endpointCofs (g m) l = A (l,m) ∧ endpointCofs (g m) l = (g m l).cof ∧
    k (e n) < (g m l).cof ∧ (g m l).cof < k l ∧ FloorPass (k i) B (r m) (l,m)

theorem FloorProfiles.event (w : FloorProfiles k i J r g)
    (u : ProfileTable k i J g A B) (n : ℕ) (he : k (e n) < k i) :
    J.Eventually (ProfileEvent k i e r g A B n) := by
  let P (m : ℕ) (l : Point δ) := endpointCofs (g m) l = A (l,m) ∧
    endpointCofs (g m) l = (g m l).cof ∧ k (e n) < (g m l).cof ∧
    (g m l).cof < k l ∧ FloorPass (k i) B (r m) (l,m)
  have hp (m : ℕ) : J.Eventually (P m) := by
    apply J.eventually_mono (J.eventually_and (u.agree m)
      (J.eventually_and (w.low m) (J.eventually_and (w.large m _ he) (w.visit u m))))
    rintro l ⟨h₁,⟨h₂,h₃⟩,h₄,h₅⟩
    exact ⟨h₁,h₂,h₄,h₃,h₅⟩
  have h (s : ℕ) : J.Eventually fun l => ∀ m ≤ s, P m l := by
    induction s with
    | zero =>
      exact J.eventually_mono (hp 0) fun _ h m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ h
    | succ s ih =>
      refine J.eventually_mono (J.eventually_and ih (hp (s+1))) fun _ h m hm => ?_
      rcases Nat.eq_or_lt_of_le hm with rfl|h'
      · exact h.2
      exact h.1 _ (Nat.le_of_lt_succ h')
  exact h n

end InfinitaryCombinatorics.PCF
