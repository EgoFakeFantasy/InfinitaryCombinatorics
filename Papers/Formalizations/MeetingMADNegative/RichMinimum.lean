import Formalizations.MeetingMADNegative.RichHomogenization

/-!
# Same-minimum-rich thinning on the actual packet universe

Richness uses a literal finite family of anchors from the old MAD,
an ultrafilter-large free carrier, and the fixed-arity lift.  In the
budgeted forcing it is crucial that homogeneous thinning costs *exactly*
the same minimal number of anchors, not just that it stays rich.
-/
namespace Formalizations.MeetingMADNegative
open Filter

def RichAt (U : Ultrafilter ℕ) (E : Set (Set ℕ)) (k r : ℕ)
    (S : Set (Finset ℕ)) : Prop :=
  ∃ (Y : Set ℕ) (A : Set (Set ℕ)), Y ∈ U ∧ A.Finite ∧ A ⊆ E ∧
    ∃ L : RichLift Y (⋃₀ A) k r, ∀ p, L.packet p ∈ S

def MinRichAt (U : Ultrafilter ℕ) (E : Set (Set ℕ)) (k r : ℕ)
    (S : Set (Finset ℕ)) : Prop :=
  RichAt U E k r S ∧ ∀ j < r, ¬ RichAt U E k j S

theorem RichAt.mono {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k r : ℕ}
    {S S' : Set (Finset ℕ)} (h : RichAt U E k r S) (hsub : S ⊆ S') :
    RichAt U E k r S' := by
  obtain ⟨Y,A,hY,hfin,hA,L,hL⟩ := h
  exact ⟨Y,A,hY,hfin,hA,L,fun p => hsub (hL p)⟩

theorem RichAt.proper {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k r : ℕ}
    {S : Set (Finset ℕ)} (h : RichAt U E k r S) : r < k := by
  obtain ⟨Y,A,hY,hfin,hA,L,hL⟩ := h
  exact L.proper

theorem richAt_exists_min {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k : ℕ}
    {S : Set (Finset ℕ)} (h : ∃ r, RichAt U E k r S) :
    ∃ r, MinRichAt U E k r S := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun j hj => Nat.find_min h hj⟩

theorem minRich_mono {U : Ultrafilter ℕ} {E : Set (Set ℕ)} {k r r' : ℕ}
    {S S' : Set (Finset ℕ)} (h : MinRichAt U E k r S)
    (h' : MinRichAt U E k r' S') (hsub : S' ⊆ S) : r ≤ r' := by
  by_contra hn
  exact h.2 r' (by omega) (h'.1.mono hsub)

/-- Arbitrary finite colors of successor packets can be homogenized
while retaining the very same anchor count. -/
theorem rich_same_budget_color (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k r : ℕ} {S : Set (Finset ℕ)}
    (hr : RichAt U E k r S) {α : Type*} [Finite α] [Nonempty α]
    (color : Finset ℕ → α) :
    ∃ v : α, RichAt U E k r {Q ∈ S | color Q = v} := by
  classical
  obtain ⟨Y,A,hY,hA,hAE,L,hL⟩ := hr
  let c : List ℕ → α := fun p =>
    if hp : p.Pairwise (· < ·) ∧ p.length = k-r ∧ ∀ x ∈ p, x ∈ Y
    then color (L.packet ⟨p,hp.1,hp.2.1,hp.2.2⟩)
    else Classical.choice inferInstance
  obtain ⟨H,hH,v,hhom⟩ := selective_list_ramsey U hu hs (k-r) c
  let Z := H ∩ Y
  have hsub : Z ⊆ Y := Set.inter_subset_right
  refine ⟨v,Z,A,inter_mem hH hY,hA,hAE,L.restrict hsub,?_⟩
  intro p
  have hp : p.points.Pairwise (· < ·) ∧ p.points.length = k-r ∧
      ∀ x ∈ p.points, x ∈ Y :=
    ⟨p.sorted,p.length_eq,fun x hx => (p.mem x hx).2⟩
  have hc := hhom p.points p.sorted p.length_eq (fun x hx => (p.mem x hx).1)
  have heq : c p.points = color (L.packet (p.widen hsub)) := by
    unfold c
    rw [dite_eq_left hp]
    rfl
  exact ⟨hL (p.widen hsub), heq.symm.trans hc⟩

/-- On a surviving successor color class the minimum remains EXACTLY r. -/
theorem minRich_same_budget_color (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k r : ℕ} {S : Set (Finset ℕ)}
    (hr : MinRichAt U E k r S) {α : Type*} [Finite α] [Nonempty α]
    (color : Finset ℕ → α) :
    ∃ v : α, MinRichAt U E k r {Q ∈ S | color Q = v} := by
  obtain ⟨v,hv⟩ := rich_same_budget_color U hu hs hr.1 color
  exact ⟨v,hv,fun j hj hsmall => hr.2 j hj
    (hsmall.mono (fun _ h => h.1))⟩

/-- A binary split into the ranked and unranked successor sets admits an
exact minimum-cost rich side, which is the rank-front step. -/
theorem minRich_same_budget_split (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k r : ℕ} {S : Set (Finset ℕ)}
    (hr : MinRichAt U E k r S) (D : Set (Finset ℕ)) :
    MinRichAt U E k r (S ∩ D) ∨ MinRichAt U E k r (S \ D) := by
  classical
  obtain ⟨v,hv⟩ := minRich_same_budget_color U hu hs hr (fun Q => decide (Q ∈ D))
  cases v
  · right
    have he : {Q ∈ S | decide (Q ∈ D) = false} = S \ D := by
      ext Q
      simp
    rwa [he] at hv
  · left
    have he : {Q ∈ S | decide (Q ∈ D) = true} = S ∩ D := by
      ext Q
      simp
    rwa [he] at hv

theorem rich_packet_large (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop)
    {E : Set (Set ℕ)} {k r : ℕ} {S : Set (Finset ℕ)}
    (hr : RichAt U E k r S) (n : ℕ) :
    ∃ Q ∈ S, ∃ x ∈ Q, n < x := by
  obtain ⟨Y,A,hY,_,_,L,hL⟩ := hr
  obtain ⟨l,hs,hlen,hm⟩ := gapRoom_unbounded (carrier_tail_nonempty U hu hY) (k-r) n
  let p : RawBase Y (k-r) := ⟨l,hs,hlen,fun x hx => (hm x hx).1⟩
  have hne : l ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
    have := L.proper
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hne
  exact ⟨L.packet p,hL p,x,L.base_subset p (List.mem_toFinset.mpr hx),(hm x hx).2.1⟩

#print axioms richAt_exists_min
#print axioms minRich_mono
#print axioms rich_same_budget_color
#print axioms minRich_same_budget_split
#print axioms rich_packet_large

end Formalizations.MeetingMADNegative
