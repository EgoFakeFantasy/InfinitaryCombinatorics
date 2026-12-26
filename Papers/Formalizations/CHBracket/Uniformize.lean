import Formalizations.CHBracket.Viable

/-!
# Uniformizing a closed witness relation after refinement

The output witness has locally constant digits. The prefix at each
level is compatible with an actual witness over every neighbourhood
of the ground address. This gives a witness at the address itself
for any relation closed under these approximations.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Witness
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {Y : ℕ → Type}
    {R : A Λ → (∀ n, Y n) → Prop} {p q : Full D} {m n : ℕ} {u v : ∀ n, Y n}


def Approx (R : A Λ → (∀ n, Y n) → Prop) (x : A Λ) (u : ∀ n, Y n) :=
  ∀ m, ∀ N ∈ 𝓝 x, ∃ y ∈ N, ∃ v, R y v ∧ EqTo m u v

def Stable (R : A Λ → (∀ n, Y n) → Prop) : Prop :=
  ∀ x u, Approx R x u → R x u

variable [OrderBot Λ] [WellFoundedLT Λ] [∀ n, Countable (Y n)]

theorem uniformize (p : Full D) (total : ∀ x, ∃ u, R x u) (closed : Stable R) :
    ∃ q ≤ p, ∃ w : A Λ → (∀ n, Y n), (∀ i, Flat (fun x => w x i)) ∧
      ∀ x, R (q.f x) (w x) := by
  obtain ⟨q,l,S,mono,h⟩ := continuous_decisions p (fun n r => ∃ v, Best R r n v)
    (fun _ _ _ k ⟨v,u⟩ => ⟨v,u.down k⟩) (fun n r _ => best_dense total n r)
  choose b best using h
  let w (x : A Λ) (i : ℕ) := b (i+1) x i
  have pref (m : ℕ) (x) : EqTo m (w x) (b m x) := by
    intro i hi
    have t : i+1 ≤ m := hi
    exact (((best (i+1) x).down (cell_mono q x (mono t) t)).agree
      ((best m x).trim t)) i (Nat.lt_succ_self _)
  refine ⟨q,l,w,fun i x => ?_,fun x => closed _ _ ?_⟩
  · filter_upwards [cell_flat q (S (i+1)) (i+1) x] with z e
    have u := best (i+1) z
    rw [e] at u
    exact u.agree (best _ _) i (Nat.lt_succ_self _)
  intro m N hn
  rw [← cell_center q (S m) m x] at hn
  obtain ⟨r,sub,neigh⟩ := cell_inside hn
  obtain ⟨a,v,ok,k⟩ := (best m x).1 _ sub
  exact ⟨r.f a,neigh a,v,ok,(pref m x).trans k⟩

theorem on_addresses (p : Full D) (total : ∀ x, ∃ u, R x u) (closed : Stable R) :
    ∃ q, ∃ l : q ≤ p, ∃ w : A Λ → (∀ n, Y n), (∀ i, Flat (fun x => w x i)) ∧
      ∀ x, R (Plan.pull l x) (w x) := by
  obtain ⟨r,_,w,hw,t⟩ := uniformize (⊤ : Full D) total closed
  let l := p.refine_le r.small (fun _ _ => WithTop.coe_lt_top _) r.chart r.fixed
  refine ⟨_,l,w,hw,fun x => ?_⟩
  rw [show Plan.pull l x = r.f x from p.chart.inj (Plan.apply_pull l x)]
  exact t x

end Witness

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
