import InfinitaryCombinatorics.PCF.GuardedTerminalLift

/-!
# One finite low cover for all late row addresses attainable on a fixed floor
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
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
def addressSlab (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i : Point δ) (d : ℕ) : Set (Point δ × ℕ) :=
  {x | ∃ n ≥ d, ∃ s, x = (s,n+1) ∧ TailAddress k (terminalFloor k B R d) i n s}

theorem FloorCover.controls_slab (h : FloorCover k B (terminalFloor k B R d) i τ A)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) :
    ∀ x ∈ addressSlab k B R i d, ∃ t ∈ A, x ∈ B (horizontalRow k 0 t) := by
  rintro _ ⟨n,hn,s,rfl,V,hV,hv⟩
  obtain ⟨t,ht,he⟩ := h.covers V hV
  have ha : V.Eventually fun j => (j,n+1) ∈ B (horizontalRow k 0 t) :=
    V.eventually_mono (V.eventually_and hV.sites he)
      fun j hj => hB.transitive _ (j,0) hj.2 (hj.1.1.2 n hn)
  have hz := hV.ultra.pushforward (fun j => (j,n+1))
  refine ⟨t,ht,?_⟩
  apply ((hB.closed _).subset : pcfClosure (rowArray k) (B _) ⊆ _)
  exact ⟨_,hz,fun hh => (hz.small_iff_not_eventually _).mp hh ha,
    (raw_height_iff hk hp hV.ultra (fun _ => n) _).mpr hv⟩

theorem FloorCover.bounds_slab (h : FloorCover k B (terminalFloor k B R d) i τ A)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B)
    (hv : OnSupport (rowArray k) (addressSlab k B R i d) ν) :
    ∃ t ∈ A, ν ≤ horizontalRow k 0 t ∧ horizontalRow k 0 t < τ := by
  classical
  obtain ⟨H,hH,hx,ht⟩ := hv
  have he : H.Eventually (addressSlab k B R i d) :=
    not_not.mp (fun hh => hx ((hH.small_iff_not_eventually _).mpr hh))
  obtain ⟨s,hs,hh⟩ := hH.exists_eventually_of_finset_cover
    (P := fun t x => x ∈ B (horizontalRow k 0 t)) h.finite.toFinset
    (H.eventually_mono he fun x hx => by
      obtain ⟨t,ht,hm⟩ := h.controls_slab hk hp hB x hx
      exact ⟨t,h.finite.mem_toFinset.mpr ht,hm⟩)
  have hs' := h.finite.mem_toFinset.mp hs
  exact ⟨s,hs',hB.tcf_le_of_mem hH ht hh,(h.label _ hs').1⟩

end InfinitaryCombinatorics.PCF
