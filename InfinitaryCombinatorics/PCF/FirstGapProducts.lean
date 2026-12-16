import InfinitaryCombinatorics.PCF.EndpointRows

/-!
# The exact late-height product at the first gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

theorem StationRowLadder.slot_extension {M : ℕ → Point δ → Prop}
    {v : ℕ → Point δ → ℕ} (p : StationRowLadder k S i M v e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hu : U.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (n : ℕ) :
    HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U) (length (c n)) := by
  have hr (l) : (horizontalRow k (v n l) l).IsRegular := rowArray_regular hk (l,v n l)
  have hj : ((Ideal.finiteSet ℕ).pushforward e).IsProper :=
    Ideal.finiteSet_isProper.pushforward _
  have hc := true_length_regular hr hj (p.actual n)
  obtain ⟨f,hf,hco⟩ := (tcf_iff_strict_sequence hr hj hc).mp (p.actual n)
  apply (tcf_iff_strict_sequence hr hu hc).mpr
  refine ⟨f,fun x y hxy => he _ (hf hxy),fun g => ?_⟩
  obtain ⟨x,hx⟩ := hco g
  exact ⟨x,he _ hx⟩

/-- Repetition and reordering of heights are allowed. Only cofiniteness
of arbitrary fixed lower bounds in the chosen ideal is used. -/
theorem FirstGapLadder.height_product (p : FirstGapLadder k μ S i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : c 0 = horizontalRow k 0 t) (hY : #Y ≤ ℵ₀)
    (hK : K.IsProper) (hr : ∀ n, K.Eventually fun y => n ≤ r y) :
    HasTrueCofinality (frame (fun y => c (r y+2)) K) (length (c 0)) := by
  have hj : ((Ideal.finiteSet ℕ).pushforward e).IsProper :=
    Ideal.finiteSet_isProper.pushforward _
  rw [he]
  refine tcf_of_minimal_pp (omegaStep_singular (hk t)) (hw t)
    (hY.trans_lt ((hk t).trans_lt (lt_omegaStep _)))
    (fun y => true_length_regular
      (fun j => rowArray_regular hk (j,aboveSlot a (r y+2) j)) hj (p.actual (r y+2)))
    (fun y => (p.same_block hk hg ht he (r y)).1) hK ?_
  intro ξ hξ
  obtain ⟨n,hn⟩ := below_omegaStep hξ
  exact K.eventually_mono (hr n) fun y hy => hn.trans_le
    (((finStep_strictMono (k t)).monotone (Nat.succ_le_succ
      (hy.trans ((Nat.le_succ _).trans (Nat.le_add_left _ a))))).trans (p.lower (r y+1)))

end InfinitaryCombinatorics.PCF
