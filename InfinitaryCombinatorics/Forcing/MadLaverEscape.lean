import InfinitaryCombinatorics.Forcing.MadLaverReading

/-!
# Local Boolean equivalence for the Laver trace

Theorem 6(3) of Chodounský–Guzmán. Neither direction presupposes an
iteration, a generic extension, or properties of a Laver poset.
-/
namespace InfinitaryCombinatorics.Forcing.MadLaver
open Set SetIdeal IdealEscape

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → ℕ → B}
  {e : List ℕ → ℕ}

theorem finite_exceptions (h : Dominates p v)
    (inj : Function.Injective e) (large : ∀ s : List ℕ, s.length ≤ e s)
    {W : Set (List ℕ)} (hw : trace.Small (· ∈ W))
    (q : B) (qp : q ≤ p) (pos : q ≠ ⊥) :
    ∃ r ≤ q, r ≠ ⊥ ∧ ∃ u : Set (List ℕ), u.Finite ∧
      ∀ s ∈ W, s ∉ u → r ⊓ cell v e s = ⊥ := by
  obtain ⟨g,hg⟩ := hw
  let f := Function.extend e g (fun _ => 0)
  have le := qp.trans (h.2 f)
  rw [leStar_ground _ h.1] at le
  obtain ⟨k,hk⟩ := compatible_piece pos le
  let r := q ⊓ ⨅ n, event (v n) (eventualTest k f n)
  have above (s : List ℕ) (ks : k ≤ e s) (i : ℕ) (nz : r ⊓ v (e s) i ≠ ⊥) :
      g s ≤ i := by
    have h' := event_of_compatible h.1 nz
      (show r ≤ event (v (e s)) (eventualTest k f (e s))
        from inf_le_right.trans (iInf_le _ _)) ks
    exact (inj.extend_apply g (fun _ => 0) s).symm.le.trans h'
  by_contra bad
  apply hit_conflict h.1 hk large hg above
  intro t tr tn n
  by_contra! hn
  refine bad ⟨t,tr.trans inf_le_left,tn,_,(finite_lt_nat n).preimage inj.injOn,
    fun s hs out => ?_⟩
  exact hn s hs (le_of_not_gt out)

theorem trace_witness (h : Dominates p v)
    (inj : Function.Injective e) (large : ∀ s : List ℕ, s.length ≤ e s) :
    Witness trace p (cell v e) := by
  intro W hw
  refine ⟨fun q qp pos => ?_,finite_exceptions h inj large hw⟩
  obtain ⟨r,rq,rn,u,hu,miss⟩ := finite_exceptions h inj large hw q qp pos
  obtain ⟨k,hk⟩ := (hu.image List.length).bddAbove
  obtain ⟨s,hs⟩ := compatible_piece rn (le_top.trans (cell_total h.1 e (k+1)).ge)
  obtain ⟨eq,nz⟩ := positive_inf_join hs
  have out : s ∉ u := fun m => Nat.not_succ_le_self k
    (eq.ge.trans (hk (mem_image_of_mem _ m)))
  exact ⟨s,fun m => nz (miss s m out),fun z =>
    nz (bot_unique ((inf_le_inf_right _ rq).trans_eq z))⟩

/-- The two equivalences use the very same condition in any complete
Boolean algebra. In particular, there is no strengthening in the
passage from Fin² destruction to trace destruction. -/
theorem trace_iff_square (p : B) :
    (Destroyed trace p ↔ Destroyed finiteSquare p) ∧
      (Destroyed finiteSquare p ↔ ∃ v, Dominates p v) := by
  refine ⟨⟨fun h => h.of_katetov square_below,fun h => ?_⟩,square_iff⟩
  obtain ⟨v,hv⟩ := square_iff.mp h
  obtain ⟨c,hc⟩ := Countable.exists_injective_nat (List ℕ)
  let e (s : List ℕ) := Nat.pair s.length (c s)
  have inj : Function.Injective e := fun _ _ eq => hc (Nat.pair_eq_pair.mp eq).2
  exact ⟨_,trace_witness hv inj (fun s => Nat.left_le_pair _ _)⟩

end InfinitaryCombinatorics.Forcing.MadLaver
