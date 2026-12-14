import InfinitaryCombinatorics.Forcing.EDDiagonal

/-! Color t by the parity of the first digit strictly above t.
One large new digit colors a whole interval beginning above all
digits already written, with no change outside the chosen coordinate. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

noncomputable def block (i : I) (t : ℕ) :=
  ⨆ n, ⨆ a > t, ⨆ _ : a % 2 = 0,
    C.real i n a ⊓ ⨅ m < n, event (C.real i m) (· ≤ t)

set_option maxHeartbeats 600000 in
private theorem block_decision {i : I} {t n a : ℕ} {b : C.Algebra}
    (prev : ∀ m < n, b ≤ event (C.real i m) (· ≤ t))
    (hit : b ≤ C.real i n a) (big : t < a) :
    b ≤ if a % 2 = 0 then C.block i t else (C.block i t)ᶜ := by
  split
  next even =>
    exact le_iSup_of_le n (le_iSup_of_le a (le_iSup_of_le big (le_iSup_of_le even
        (le_inf hit (le_iInf fun m => le_iInf (prev m))))))
  next odd =>
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra nz
    unfold block at nz
    obtain ⟨m,mz⟩ := positive_inf_join nz
    obtain ⟨c,cz⟩ := positive_inf_join mz
    obtain ⟨tc,u⟩ := positive_inf_join cz
    obtain ⟨even,pos⟩ := positive_inf_join u
    have valid := C.partition EventuallyDifferent.large i
    rcases lt_trichotomy m n with lt | rfl | lt
    · have z : b ⊓ C.real i m c ≠ ⊥ := fun e =>
        pos (bot_unique ((inf_le_inf_left _ inf_le_left).trans_eq e))
      exact tc.not_ge (event_of_compatible (i := m) (a := c) (T := (· ≤ t)) valid z (prev m lt))
    · have ne : a ≠ c := fun e => odd (e.symm ▸ even)
      exact pos (bot_unique ((inf_le_inf hit inf_le_left).trans_eq (valid.2 m a c ne)))
    have z : b ⊓ (C.real i m c ⊓ ⨅ j < m, event (C.real i j) (· ≤ t)) ⊓
        C.real i n a ≠ ⊥ := fun e =>
      pos (bot_unique ((le_inf le_rfl (inf_le_left.trans hit)).trans_eq e))
    exact big.not_ge (event_of_compatible (i := n) (a := a) (T := (· ≤ t)) valid z
      (inf_le_right.trans (inf_le_right.trans ((iInf_le _ n).trans (iInf_le _ lt)))))

theorem block_interval (i : I) (p : C.Poset) (side : Bool) :
    ∃ (r : C.Poset) (k : ℕ), ∀ n : ℕ, ∃ q ≤ p,
      (∀ j, j ≠ i → (raw q).atCoord j = (raw r).atCoord j) ∧
      ∀ t ≥ k, t < n → cone q ≤ if side then C.block i t else (C.block i t)ᶜ := by
  obtain ⟨r,m,append⟩ := C.append_fixed EventuallyDifferent.large i p
  let d (j : Fin (C.len i p)) := C.read i p j.val j.isLt
  refine ⟨r,Finset.univ.sup d,fun n => ?_⟩
  let a := 2 * (m+n+1) + if side then 0 else 1
  have vals : m < a ∧ n ≤ a ∧ (a % 2 = 0 ↔ side = true) := by
    cases side <;> simp [a] <;> omega
  obtain ⟨q,l,_,hit,fixed⟩ := append a vals.1
  refine ⟨q,l,fixed,fun t kt tn => ?_⟩
  suffices prev : ∀ j < C.len i p, cone q ≤ event (C.real i j) (· ≤ t) by
    simpa only [vals.2.2] using C.block_decision prev hit (tn.trans_le vals.2.1)
  intro j hj
  have bound : C.read i p j hj ≤ t :=
    (Finset.le_sup (f := d) (Finset.mem_univ (⟨j,hj⟩ : Fin (C.len i p)))).trans kt
  exact (cone_mono l).trans (le_iSup_of_le _ (le_iSup_of_le bound
    (PrefixNames.decides (D := fun _ => ℕ) (C.len i) (C.read i) hj)))

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration
