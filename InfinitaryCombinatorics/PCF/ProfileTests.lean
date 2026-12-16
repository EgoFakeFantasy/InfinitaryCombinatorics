import InfinitaryCombinatorics.PCF.ProfileReadout

/-!
# Finite tests on each member of the common table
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

theorem FloorProfiles.visit (w : FloorProfiles k i J r g)
    (u : ProfileTable k i J g A B) (m : ℕ) :
    J.Eventually fun l => FloorPass (k i) B (r m) (l,m) := by
  have ht := tcf_of_eventual_eq (endpointCofs_regular (g m))
    (fun l => u.matrix.regular (l,m)) w.proper
    (true_length_regular (endpointCofs_regular (g m)) w.proper (w.actual m))
    (u.agree m) (w.actual m)
  have hw := (u.matrix.system.readout_iff u.matrix.regular u.matrix.prog
    (fun y => (show #(Point δ) = δ from mk_ord_toType _).trans_lt (u.size y))
    w.proper (fun l => (l,m))).mp ht
  have hc (s : ℕ) (hs : s ≤ r m) :
      J.Eventually fun l => ∀ n < s, (l,m) ∉ B (finStep (k i) (n+1)) := by
    induction s with
    | zero => exact J.eventually_of_forall fun _ n hn => (Nat.not_lt_zero n hn).elim
    | succ s ih =>
      have hl := hw.2 _ (finStep_strictMono (k i) (Nat.succ_lt_succ hs))
      apply J.eventually_mono (J.eventually_and (ih (Nat.le_of_succ_le hs)) hl)
      rintro l h n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h'|rfl
      · exact h.1 n h'
      exact h.2
  exact J.eventually_and hw.1 (hc _ le_rfl)

end InfinitaryCombinatorics.PCF
