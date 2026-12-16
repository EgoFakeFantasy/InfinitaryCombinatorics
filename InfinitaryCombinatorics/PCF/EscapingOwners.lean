import InfinitaryCombinatorics.PCF.EscapeValue

/-!
# All height selections under the calibrated cap on one ultrafilter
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

theorem LowCutAssembly.positive_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsUltrafilterDual) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => g l ≤ H (q l) l) :
    HasTrueCofinality (frame (fun l => horizontalRow k (R + g l + 1) (q l)) U)
      (length τ) ↔
    HasTrueCofinality (frame (fun l => v (q l) (g l) l) U) (length τ) := by
  classical
  by_cases hM : ∃ M : Point δ → ℕ, U.Eventually fun l => g l ≤ M (q l)
  · obtain ⟨M,hm⟩ := hM
    exact z.same_law_iff (h := fun l => g l + 1) (M := fun j => M j + 1)
      hr hj he hu.1 hle (U.eventually_mono hm fun _ h' => Nat.succ_le_succ h')
  have hg (M : Point δ → ℕ) : U.Eventually fun l => M (q l) < g l :=
    U.eventually_mono ((hu.eventually_or_eventually_not
      (fun l => g l ≤ M (q l))).resolve_left fun h' => hM ⟨M,h'⟩) fun _ h' => not_le.mp h'
  exact (hr.escape_rows hu.1 hg).trans (z.escape_low hr.aleph hj he hu.1 hle hz hg)

/-- Terminal and all late positive slots may be mixed on exactly U.
The only surviving guard is the cap from the true low EUB profiles. -/
theorem LowCutAssembly.capped_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsUltrafilterDual) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l + 1) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  rcases hu.eventually_or_eventually_not (fun l => h l = 0) with heq|hne
  · exact z.same_law_iff (M := fun _ => 0) hr hj he hu.1 hle
      (U.eventually_mono heq fun _ h' => h'.le)
  let y (l) := h l - 1
  have hy : U.Eventually fun l => y l ≤ H (q l) l :=
    U.eventually_mono hz fun l hl => by dsimp [y]; omega
  have co (P : Point δ → ℕ → Cardinal.{u}) (hP : ∀ l m, (P l m).IsRegular) :
      HasTrueCofinality (frame (fun l => P l (h l)) U) (length τ) ↔
      HasTrueCofinality (frame (fun l => P l (y l + 1)) U) (length τ) := by
    have eq : U.Eventually fun l => P l (h l) = P l (y l + 1) :=
      U.eventually_mono hne fun l hl => congrArg (P l) (by dsimp [y]; omega)
    have ha l := hP l (h l)
    have hb l := hP l (y l + 1)
    exact ⟨fun t => tcf_of_eventual_eq ha hb hu.1 (true_length_regular ha hu.1 t) eq t,
      fun t => tcf_of_eventual_eq hb ha hu.1 (true_length_regular hb hu.1 t)
        (U.eventually_mono eq fun _ h' => h'.symm) t⟩
  have ha := co (fun l m => widthAssigned k R (q l,m))
    (fun l m => rowArray_regular hr.aleph (q l,aboveSlot R m (q l)))
  have hb := co (fun l m => cutProfile (v (q l)) (H (q l)) m l)
    (fun l m => ((z.layers (q l) (z.addr l)).bound m l).1)
  exact ha.trans ((z.positive_iff hr hj he hu hle hy).trans hb.symm)

end InfinitaryCombinatorics.PCF
