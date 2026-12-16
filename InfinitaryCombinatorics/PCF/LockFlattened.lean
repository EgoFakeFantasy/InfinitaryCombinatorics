import InfinitaryCombinatorics.PCF.LockedReadings

/-!
# The original late inner schedule works for every proper owner law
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

/-- Use the original length function, including its already chosen
values off the support. No dependence on the selected outer law. -/
theorem ReturnedCutSpine.locked_length (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (z : LockedReadings k i t a R' e f x c d')
    (h : CutRowData k μ G C) (n : ℕ)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward f).Le K) :
    SplitRowLength k i a n e x q B K (fun j => B j (n+1)) (c (a+n+1)) := by
  have hp : ((Ideal.finiteSet ℕ).pushforward e).Le K :=
    fun Y hy => he _ (z.refinement Y hy)
  have hw := w.split hk hp
  have hr (j) := (w.input.labels j (n+1)).1
  have hs (l) := finStep_regular (h.aleph l) (a+n)
  have ht (j) (hj : j ∈ range e) : HasTrueCofinality
      (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j))
      (length (B j (n+1))) := by
    obtain ⟨u,d,p⟩ := w.layers j hj
    exact p.actual (n+1)
  obtain ⟨Φ,hΦ⟩ := hw.order hr hs ht
  have hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le
      (K.fubini (innerCutLaw x)) := fun _ ha => he _ ha
  have hu := horizontalRow_extension h.aleph z.proper hw.proper_flat hl (z.flat (a+n+1))
  exact ⟨hw,fun _ _ => rfl,hr,ht,(hΦ.tcf hk hw.proper_flat hr hs).mpr hu,hu,
    ((finStep_strictMono_base _) (h.strict w.self.later)).le.trans (z.late n).1,
    true_length_regular hs hw.proper_flat hu⟩

end InfinitaryCombinatorics.PCF
