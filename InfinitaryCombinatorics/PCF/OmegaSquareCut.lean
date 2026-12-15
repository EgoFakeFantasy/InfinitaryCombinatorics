import InfinitaryCombinatorics.PCF.PureEscapeWindow

/-!
# A strict ω² lower bound for any nonterminal value

The only local assumption on the law is that it sees every tail
below the uncountably cofinal cut. In particular the illegal
value need not be least, or have a scale modulo bounded sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- Supremum of the finite iterates of the ω-successor block. -/
noncomputable def omegaSquareStep (χ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ n : ℕ, omegaStep^[n] χ

theorem PureEscapeWindow.recipient {m : ℕ} (h : PureEscapeWindow k C i τ m)
    (hk : ∀ j, ℵ₀ ≤ k j) :
    ∃ t, omegaStep^[m] (k i) ≤ k t ∧ k t < τ := by
  obtain ⟨X,hx,ha,d,hd⟩ := h
  obtain ⟨V,hv,hle⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper ha)
  have hi := (cutWindow.law hv hle
    (show X ⊆ X ∩ Iio i from fun _ hj => ⟨hj,(hx hj).2⟩)).1
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => d))
    (fun j => finStep_regular (hk j) d) hv
  obtain ⟨hlt,t,ht',he⟩ := hd d le_rfl V hi ν ht
  exact ⟨t,ht',((lt_finStep_succ _ _).trans_eq he).trans hlt⟩

theorem CutLaw.omegaSquare_lt (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0)) :
    omegaSquareStep (k i) < τ := by
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  have hr' (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  obtain ⟨ν,hν,hν'⟩ := ultra_tcf_indexed hr' h.ultra
  have hτ : τ.IsRegular := unique_tcf _ hν' ht ▸ hν
  have hω := (hk i).trans_lt (h.lower hc hg hi hs hr' (base_lt_horizontalRow k 0) ht)
  let a (m : ULift.{u} ℕ) := omegaStep^[m.down] (k i)
  have hlt' (m : ULift.{u} ℕ) : a m < τ := by
    obtain ⟨t,hl,hu⟩ :=
      (h.pure_escape_window hk hp hc hg hx hs hw hr hcf hlt ht hn m.down).recipient hk
    exact hl.trans_lt hu
  have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0,hτ.cof_ord] using hω) hlt'
  exact lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup

end InfinitaryCombinatorics.PCF
