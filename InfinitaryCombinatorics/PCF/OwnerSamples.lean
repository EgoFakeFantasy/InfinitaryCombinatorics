import InfinitaryCombinatorics.PCF.OwnerEndpoint

/-!
# Simultaneous tests on every finite owner square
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
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}

theorem owner_eventually_below {P₀ : ℕ → Point δ → Prop}
    (h₀ : ∀ n, J.Eventually (P₀ n)) (s : ℕ) :
    J.Eventually fun j => ∀ m ≤ s, P₀ m j := by
  induction s with
  | zero =>
    refine J.eventually_mono (h₀ 0) fun j hj m hm => ?_
    rw [Nat.eq_zero_of_le_zero hm]
    exact hj
  | succ s ih =>
    refine J.eventually_mono (J.eventually_and ih (h₀ (s+1))) fun j hj m hm => ?_
    rcases hm.eq_or_lt with rfl|h'
    · exact hj.2
    exact hj.1 _ (Nat.le_of_lt_succ h')

structure OwnerTest (d : ℕ → ProfileRequest k e x L c a R)
    (g : ℕ → Point δ → Ordinal.{u}) (η : ℕ → Point δ → Cardinal.{u})
    (Z : Set (Point δ)) (q : Point δ → Point δ) (m n : ℕ) (j : Point δ) : Prop where
  actual : NativeEndpoint (d m) (g m) j (η m j)
  profile : ownerSpectrum Z q (endpointCofs (g m)) j =
    insert (η m j) (endpointCofs (g m) '' ownerPacket Z q j)
  raw : ownerSpectrum Z q (horizontalRow k n) j =
    insert (L n j) (horizontalRow k n '' ownerPacket Z q j)
  avoid : Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
    (ownerSpectrum Z q (horizontalRow k n) j)
  separate : (d m).rank ≠ (d n).rank →
    Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
      (ownerSpectrum Z q (endpointCofs (g n)) j)

theorem SharedCutWitness.owner_test (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hs : ∀ m, EndpointSource (d m) i q (g m) (η m))
    (m n : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually (OwnerTest d g η Z q m n) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hx : J.Eventually fun j => (d m).rank ≠ (d n).rank →
      Disjoint (ownerSpectrum Z q (endpointCofs (g m)) j)
        (ownerSpectrum Z q (endpointCofs (g n)) j) := by
    by_cases hm : (d m).rank = (d n).rank
    · exact J.eventually_of_forall fun _ h' => (h' hm).elim
    exact J.eventually_mono (w.apart v (m := m) (n := n) hm) fun _ ha _ => ha
  have he : J.Eventually (range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => mem_range_self m
  have hv := w.apart_raw v hk (m := m) (d m).late n
  apply J.eventually_mono (J.eventually_and he (J.eventually_and
    (w.profile_packet v (m := m) (hs m)) (J.eventually_and hv hx)))
  rintro j ⟨hj,⟨ht,hy⟩,ha,hb⟩
  exact ⟨ht,hy,w.original_packet v hk hj n,ha,hb⟩

end InfinitaryCombinatorics.PCF
