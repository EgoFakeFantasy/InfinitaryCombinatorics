import InfinitaryCombinatorics.PCF.CutSpineAmbient

/-!
# Triple landing on every legal intermediate cofinality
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
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

/-- All scales and the law are supplied before choosing the
stationary set. It depends on the desired cofinality. -/
theorem OrderedCutSpine.landing (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (p : SplitRowLength k i a n e x q B K D τ)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (hY : RowScale K Y) (hF : RowScale (K.fubini (innerCutLaw x)) F)
    (hv : ν.IsRegular) (hg : k i < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
      ScaleCut (K.fubini (innerCutLaw x)) F α g ∧
      ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
      (∀ ρ < k i, (K.fubini (innerCutLaw x)).Eventually fun l => ρ < (g l).cof) ∧
      SplitBoundary K (innerCutLaw x) s z g ∧ ScaleCut K Y α (sectionOrd z) ∧
      K.Eventually fun j => ScaleCut (innerCutLaw x j) (s j) (z j) g} := by
  have hI : ℵ₀ ≤ #(Point δ) := h.uncountable.le.trans (mk_ord_toType _).ge
  haveI : Infinite (Point δ) := infinite_iff.mpr hI
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  have hw : SplitScales K (innerCutLaw x) (range e) q s := ⟨p.law,hs⟩
  exact hw.common_landing hY hF (fun l => finStep_regular (h.aleph l) (a+n)) p.total
    hm (h.size i) (w.flat_limit h he hi n) hv hg hl

end InfinitaryCombinatorics.PCF
