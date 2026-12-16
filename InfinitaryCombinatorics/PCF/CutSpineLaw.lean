import InfinitaryCombinatorics.PCF.SplitCommonLanding

/-!
# Original supports and tails of the split law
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

theorem OrderedCutSpine.split (w : OrderedCutSpine k μ S i a R e x q B)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    SplitLaw K (innerCutLaw x) (range e) q :=
  ⟨hk,he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self),
   fun _ _ => Ideal.finiteSet_isProper.pushforward _,
   fun j hj => (innerCutLaw x j).eventually_mono (w.cells j hj) fun _ h => h.1⟩

theorem OrderedCutSpine.flat_sites (w : OrderedCutSpine k μ S i a R e x q B)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (K.fubini (innerCutLaw x)).Eventually (S ∩ Iio i : Set (Point δ)) := by
  apply K.eventually_mono (show K.Eventually (range e : Set (Point δ)) from
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self))
  rintro _ ⟨m,rfl⟩
  obtain ⟨t,b,p⟩ := w.layers (e m) (mem_range_self _)
  exact (Ideal.finiteSet ℕ).eventually_of_forall fun r =>
    ⟨(p.sites r).1,lt_trans (p.sites r).2 (w.outer m)⟩

theorem OrderedCutSpine.flat_tail (w : OrderedCutSpine k μ S i a R e x q B)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (l) (hl : l < i) :
    (K.fubini (innerCutLaw x)).Eventually fun u => l < u := by
  have hE : K.Eventually (range e : Set (Point δ)) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  have ht : K.Eventually fun j => l < j := he _ (w.cofinal l hl)
  apply K.eventually_mono (K.eventually_and hE ht)
  intro j hj
  obtain ⟨t,b,p⟩ := w.layers j hj.1
  exact p.finalSeg _ hj.2

theorem OrderedCutSpine.flat_limit (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hi : Order.IsSuccLimit i) (n : ℕ) (ρ) (hρ : ρ < k i) :
    (K.fubini (innerCutLaw x)).Eventually fun l => ρ < finStep (k l) (a+n+1) := by
  obtain ⟨j,hj,hj'⟩ := h.continuous i hi _ hρ
  exact (K.fubini (innerCutLaw x)).eventually_mono (w.flat_tail he j hj)
    fun l hl => (hj'.trans (h.strict hl)).trans (lt_finStep_succ _ _)

end InfinitaryCombinatorics.PCF
