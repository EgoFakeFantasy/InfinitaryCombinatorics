import InfinitaryCombinatorics.PCF.AllInnerLengths

/-!
# Two different products over the same thinned owner ladder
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

/-- Slot zero is the terminal row, positive slots are the actual
finite successor rows.  c records the flattened readings and d the
direct ones on the owners. No equality between them is assumed. -/
structure FullReturnProducts (k : Point δ → Cardinal.{u}) (e f : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (c d : ℕ → Cardinal.{u}) : Prop where
  increasing : StrictMono f
  sites : ∀ m, f m ∈ range e
  refinement : ((Ideal.finiteSet ℕ).pushforward e).Le ((Ideal.finiteSet ℕ).pushforward f)
  proper : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).IsProper
  flat : ∀ n, HasTrueCofinality
    (frame (horizontalRow k n) (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)))
    (length (c n))
  direct : ∀ n, HasTrueCofinality
    (frame (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward f)) (length (d n))

theorem ReturnedCutSpine.thin (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (h : CutRowData k μ G C) :
    ∃ f c d, FullReturnProducts k e f x c d := by
  classical
  obtain ⟨L,hL,hx⟩ := w.all_lengths h
  let A : ℕ ⊕ ℕ → Point δ → Cardinal.{u} := Sum.elim L (horizontalRow k)
  have hp (n : ℕ ⊕ ℕ) (j : Point δ) : (A n j).IsRegular ∧ #(Point δ) < A n j := by
    rw [Point,mk_ord_toType]
    cases n with
    | inl n => exact hL n j
    | inr n =>
      exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  obtain ⟨f,u,hf,hz,hl,ht⟩ := thin_return_ladder w.returned.increasing
    (A := A) (fun n j => (hp n j).1) (fun n j => (hp n j).2)
  have hk := Ideal.finiteSet_isProper.pushforward f
  have hw := w.split hk hl
  refine ⟨f,u ∘ Sum.inl,u ∘ Sum.inr,hf,hz,hl,hw.proper_flat,?_,fun n => ht (.inr n)⟩
  intro n
  have hr (j) := (hL n j).1
  have hs (j) : (horizontalRow k n j).IsRegular := rowArray_regular h.aleph (j,n)
  obtain ⟨Φ,hΦ⟩ := hw.order hr hs (fun j hj => hx j hj n)
  exact (hΦ.tcf hk hw.proper_flat hr hs).mp (ht (.inl n))

end InfinitaryCombinatorics.PCF
