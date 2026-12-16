import InfinitaryCombinatorics.PCF.LockedEndpoint

/-!
# Simultaneous stationary landings over proper owner laws, including Fréchet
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem ReturnedCutSpine.locked_landing (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (z₀ : LockedReadings k i t a R' e f x c d')
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (hr : R' ≤ r) (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward f).Le K)
    (p : SplitRowLength k i a n e x q B K D τ)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (hY : RowScale K Y) (hF : RowScale (K.fubini (innerCutLaw x)) F) :
    PcfProject.Stationary {α : Point τ | ∃ (g : Point δ → Ordinal.{u}) (z : Section D),
      SplitCutReadings K (innerCutLaw x) s Y F α z g (k i) (finStep (k i) (r+1)) ∧
      SplitBoundary K (innerCutLaw x) s z g ∧
      ScaleCut (K.fubini (innerCutLaw x)) (flattenScale q s Y) α g ∧
      (K.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l} := by
  have hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le
      (K.fubini (innerCutLaw x)) := fun _ h => he _ h
  have hu := (w.locked_length z₀ h n hk he).flat
  have hv := (finStep_lt_omegaStep (k i) (r+1)).trans
    ((z₀.late n).2.trans_eq (unique_tcf _ hu p.flat))
  refine PcfProject.stationary_mono ?_ (w.profiled_landing h hi
    (fun Y hy => he _ (z₀.refinement Y hy)) p hs hY hF
    (finStep_regular (h.aleph i) r) (lt_finStep_succ _ _) hv)
  rintro α ⟨_,g,z,hc,hb,hf⟩
  exact ⟨g,z,hc,hb,hf,z₀.low h.aleph hr hl hF hc.cut
    (hc.ambient _ p.law.proper_flat (fun _ h => h)).1⟩

end InfinitaryCombinatorics.PCF
