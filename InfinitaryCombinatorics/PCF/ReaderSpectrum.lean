import InfinitaryCombinatorics.PCF.PairedTcf

/-!
# One low reader reflects the exact spectrum in every prescribed outer cone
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

/-- At every prescribed outer ideal the spectrum is not merely included
in the spectrum of the low table: the projected law reads back every
value, even if the deciding laws are not dual to ultrafilters. -/
theorem LowCutAssembly.reader_spectrum (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (∃ P : Ideal (Point δ × ℕ), P.IsProper ∧ K.Le (P.pushforward Prod.fst) ∧
      HasTrueCofinality (frame (widthAssigned k R) P) (length τ)) ↔
    (∃ U : Ideal (Point δ), U.IsProper ∧ (K.fubini (innerCutLaw x)).Le U ∧
      HasTrueCofinality (frame (widthProfile v H q (ownerColour x H q)) U)
        (length τ)) := by
  let a := ownerColour x H q
  constructor
  · rintro ⟨V,hv,hv',ht⟩
    have he' : ((Ideal.finiteSet ℕ).pushforward e).Le (V.pushforward Prod.fst) :=
      fun A h' => hv' A (he A h')
    obtain ⟨hu,hle,hq⟩ := z.colour_lift hv he'
    exact ⟨V.fubini (ownerSlice x),hu,fun A h' => hle A (hv' _ h'),
      (z.paired_tcf hr hv he' hu hle hq).mp ht⟩
  rintro ⟨U,hu,hle,ht⟩
  have hh := z.proper_capped_iff (h := a) (τ := τ) hr hj he hu hle
    (U.eventually_of_forall fun _ => min_le_right _ _)
  exact ⟨U.pushforward (fun l => (q l,a l)),hu.pushforward _,
    (z.split hj he).project_le hle, (hr.paired_iff hu q a).mpr (hh.mpr ht)⟩

end InfinitaryCombinatorics.PCF
