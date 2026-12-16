import InfinitaryCombinatorics.PCF.WidthAssignment

/-!
# Same-law equivalence before and after finite-width lowering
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

/-- The two products have unequal coordinates on the relevant
support. They nonetheless have the same true cofinalities on U,
not just on some auxiliary ultrafilter. -/
theorem LowCutAssembly.same_law_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hm : U.Eventually fun l => h l ≤ M (q l)) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  let p (l) := (q l,h l)
  let r (a : Point δ × ℕ) := (a.1,aboveSlot R a.2 a.1)
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (x : Point δ × ℕ) : #(Point δ) < rowArray k x :=
    (hr.size x.1).trans (base_lt_horizontalRow k _ _)
  have h₁ := hr.system.readout_iff (τ := τ) ha hp hi hu (r ∘ p)
  have h₂ := hr.system.readout_iff (τ := τ) ha hp hp (hu.pushforward p) r
  exact h₁.trans (h₂.symm.trans (z.pair_iff hr.aleph hj he hu hle hm))

theorem LowCutAssembly.separated (z : LowCutAssembly k S i R e x v H q)
    (hg : StrictMono k) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hle : (K.fubini (innerCutLaw x)).Le U) (h : Point δ → ℕ) :
    U.Eventually fun l => widthProfile v H q h l < k l ∧ k l < k (q l) ∧
      k (q l) < widthAssigned k R (q l,h l) := by
  have hm : K.Eventually (range e) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply hle
  apply K.eventually_mono hm
  intro j hj
  have ha : (innerCutLaw x j).Eventually fun l => l < j :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => ((z.layers j hj).sites m).2
  apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and ha (z.cells _ hj))
  intro l hl
  exact ⟨((z.layers (q l) (z.addr l)).bound (h l) l).2,
    hg (hl.1.trans_eq hl.2.1.symm),base_lt_horizontalRow k _ _⟩

end InfinitaryCombinatorics.PCF
