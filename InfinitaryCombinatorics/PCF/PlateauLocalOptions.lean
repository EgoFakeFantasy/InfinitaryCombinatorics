import InfinitaryCombinatorics.PCF.PlateauSchedule

/-!
# A local reading supported on the plateau is below the global base or exactly the target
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

theorem TerminalPlateau.local_value (u : TerminalPlateau G μ T r d)
    (h : CutRowData k μ G C) (hv : V.IsProper) (he : V.Eventually T)
    (hn : n = 0 ∨ d < n)
    (ht : HasTrueCofinality (frame (horizontalRow k n) V) (length τ)) :
    τ < μ ∨ τ = finStep μ (r+1) := by
  have hr := rowArray_regular h.aleph
  have hp (t : Point δ × ℕ) : δ < rowArray k t :=
    (h.large t.1).trans (base_lt_horizontalRow k t.2 t.1)
  have hs (j : Point δ) (hj : j ∈ T) : LabelScreen G μ (finStep μ (r+1)) (j,n) := by
    cases n with
    | zero => exact u.terminal j hj
    | succ m => exact u.late j hj m (Nat.le_of_lt_succ (hn.resolve_left (Nat.succ_ne_zero _)))
  obtain ⟨hm,hl⟩ := (h.system.readout_iff hr (fun t => h.pair_small.trans_lt (hp t))
    (fun t => (mk_ord_toType δ).trans_lt (hp t)) hv (fun j => (j,n))).mp ht
  rcases lt_or_ge τ μ with hh|hh
  · exact Or.inl hh
  have hμ : μ < τ := lt_of_le_of_ne hh (fun h' =>
    h.singular.not_isRegular (h' ▸ true_length_regular (h.reading n).regular hv ht))
  refine Or.inr (le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_))
  · intro hh'
    exact hv.not_eventually_of_forall_not (fun j hj => hj.2 (hs j hj.1).1)
      (V.eventually_and he (hl _ hh'))
  intro hh'
  exact hv.not_eventually_of_forall_not (fun j hj => (hs j hj.1).2 _ hμ hh' hj.2)
    (V.eventually_and he hm)

theorem TerminalPlateau.late_label (u : TerminalPlateau G μ T r d)
    (q : AddressTable k μ D p') (h : CutRowData k μ G C)
    {x : CutFiber (HighContact k E a)} (hx : x ∈ fiberRegion (HighContact k E a) D)
    (ht : x.law.Eventually T) (hn : max a d ≤ n) :
    (∃ j, p' x n = .inl (j,n) ∧ x.site < j ∧ omegaStep (k x.site) ≤ k j) ∨
      p' x n = .inr (ULift.up r) := by
  rcases q.late h hx n ((le_max_left _ _).trans hn) with ho|⟨t,_,he⟩
  · exact Or.inl ho
  have hl := u.local_value h x.valid.1.ultra.1 ht
    (Or.inr (Nat.lt_succ_of_le ((le_max_right _ _).trans hn))) (q x hx n).2
  rw [he] at hl
  have hs : finStep μ (t+1) = finStep μ (r+1) := hl.resolve_left (lt_finStep_succ μ t).not_gt
  have e := Nat.succ.inj ((finStep_strictMono μ).injective hs)
  exact Or.inr (e ▸ he)

end InfinitaryCombinatorics.PCF
