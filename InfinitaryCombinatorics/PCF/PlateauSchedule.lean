import InfinitaryCombinatorics.PCF.TraceDemand

/-!
# Allow the row choice to depend on the entire site and inner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem TerminalPlateau.address (u : TerminalPlateau G μ T r d)
    (q : AddressTable k μ D p) (hD : IsClub D) (w : ClubReservoir E P)
    (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (hp : K.IsProper)
    (hl : (cutFiberIdeal P hd h.uncountable).Le K) (ht : (K.fubini CutFiber.law).Eventually T)
    (hm : K.Eventually fun x => d ≤ m x) :
    HasTrueCofinality (frame (addressValue k μ) (K.pushforward fun x => p x (m x)))
      (length (finStep μ (r+1))) := by
  have hq := (q.moving hD w.toClubPressure h hd m).extend hl
  apply (hq.proper_iff hp).mp
  apply u.read (z := id) h h.pair_small (hq.proper hp)
  · exact w.trace_sites hd h.uncountable hl h hc
  · exact ht
  exact K.eventually_mono hm fun x hx => x.law.eventually_of_forall fun _ =>
    Or.inr (Nat.lt_succ_of_le hx)

theorem TerminalPlateau.fiber_terminal (u : TerminalPlateau G μ T r d)
    (w : ClubReservoir E P) (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ i, ξ < k i) (hp : K.IsProper)
    (hl : (cutFiberIdeal P hd h.uncountable).Le K) (ht : (K.fubini CutFiber.law).Eventually T) :
    HasTrueCofinality (frame (horizontalRow k 0) (K.fubini CutFiber.law))
      (length (finStep μ (r+1))) := by
  have hpro : (K.fubini CutFiber.law).IsProper := fun hs =>
    hp.not_eventually_of_forall_not (P := fun x => x.law.Small (fun _ => True))
      (fun x => (x.cut w.toClubPressure).ultra.1) hs
  exact u.fixed h hpro (w.trace_sites hd h.uncountable hl h hc) ht (Or.inl rfl)

end InfinitaryCombinatorics.PCF
