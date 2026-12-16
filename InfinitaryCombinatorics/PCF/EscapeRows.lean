import InfinitaryCombinatorics.PCF.EscapeCut

/-!
# Ownerwise divergence recovers the genuine high terminal reading
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}

/-- No formal low product is used here: the original pp at each
owner's omega block fixes every signed generator test on the high side. -/
theorem CutRowData.escape_rows (hr : CutRowData k μ G C)
    (hu : U.IsProper)
    (hg : ∀ M : Point δ → ℕ, U.Eventually fun l => M (q l) < g l) :
    HasTrueCofinality (frame (fun l => horizontalRow k (R + g l + 1) (q l)) U)
      (length τ) ↔
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q)) (length τ) := by
  let p (l) := (q l,R + g l + 1)
  let t (j : Point δ) := (j,(0 : ℕ))
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (y : Point δ × ℕ) : #(Point δ) < rowArray k y :=
    (hr.size y.1).trans (base_lt_horizontalRow k _ _)
  have h' (ξ) : U.Eventually fun l => (p l ∈ G ξ ↔ t (q l) ∈ G ξ) := by
    choose M hM using hr.system.block_agreement hr.aleph hr.size hr.vertical ξ
    exact U.eventually_mono (hg M) fun l hl =>
      hM (q l) (q l) rfl _ (hl.le.trans (Nat.le_add_left _ _))
  refine (hr.system.readout_iff ha hp hi hu p).trans (Iff.trans ?_
    (hr.system.readout_iff ha hp hi (hu.pushforward q) t).symm)
  constructor
  · intro hh
    exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ hh' => hh'.1.mp hh'.2,
      fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
        fun _ h ht => h.2 (h.1.mpr ht)⟩
  intro hh
  exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ h => h.1.mpr h.2,
    fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
      fun _ h ht => h.2 (h.1.mp ht)⟩

end InfinitaryCombinatorics.PCF
