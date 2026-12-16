import InfinitaryCombinatorics.PCF.OwnerThreshold

/-!
# Truncating a raw address preserves true cofinality without changing the law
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
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}

theorem LowCutAssembly.clip_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (h : Point δ → ℕ) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
    HasTrueCofinality (frame (fun l =>
      widthAssigned k R (q l,min (h l) (H (q l) l + 1))) U) (length τ) := by
  let p (l) := (q l,aboveSlot R (h l) (q l))
  let r (l) := (q l,aboveSlot R (min (h l) (H (q l) l + 1)) (q l))
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (s : Point δ × ℕ) : #(Point δ) < rowArray k s :=
    (hr.size s.1).trans (base_lt_horizontalRow k _ _)
  have h' (ξ) : U.Eventually fun l => (p l ∈ G ξ ↔ r l ∈ G ξ) :=
    hle _ (z.clip_test hr he h ξ)
  refine (hr.system.readout_iff ha hp hi hu p).trans (Iff.trans ?_
    (hr.system.readout_iff ha hp hi hu r).symm)
  constructor
  · intro hh
    exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ hl => hl.1.mp hl.2,
      fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
        fun _ hl ht => hl.2 (hl.1.mpr ht)⟩
  intro hh
  exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ hl => hl.1.mpr hl.2,
    fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
      fun _ hl ht => hl.2 (hl.1.mp ht)⟩

end InfinitaryCombinatorics.PCF
