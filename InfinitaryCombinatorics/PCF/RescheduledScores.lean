import InfinitaryCombinatorics.PCF.ContactScores

/-!
# User of the lift may reselect a slot separately on each sampled law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E S T : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {J Y : Type u} {r : Point δ → ℕ} {H : J → Point δ → ℕ}
  {D : Ideal Y} {e : Y → CutFiber P} {ν : J → Cardinal.{u}}
  {F B : J → Set (Point δ)} {z : J → Y → Cardinal.{u}} {s : ℕ → Y → Cardinal.{u}}
  {e' : Y → CutFiber (HighContact k E a)}

/-- The section here is chosen after the sample. The right-hand product
is over these genuine laws, not over a previously fixed list of source schedules. -/
theorem ScheduledLift.reselect (t : ScheduledLift k V H F B e' D z s)
    (h : CutRowData k μ G C) (m : Y → ℕ) :
    HasTrueCofinality (frame (fun y => s (m y) y) D) (length τ) ↔
      HasTrueCofinality (frame (rowArray k)
        (D.fubini fun y => (e' y).law.pushforward (fun j => (j,m y)))) (length τ) := by
  let W (y : Y) := (e' y).law.pushforward (fun j => (j,m y))
  have hr := rowArray_regular h.aleph
  have hp (x : Point δ × ℕ) : δ < rowArray k x :=
    (h.large x.1).trans (base_lt_horizontalRow k x.2 x.1)
  have hw (y : Y) := ((t.high y).1.ultra).pushforward (fun j => (j,m y))
  have ht (y : Y) :
      HasTrueCofinality (frame (rowArray k) (W y)) (length (s (m y) y)) :=
    (readout_tcf_iff (fun j => (j,m y)) hr (fun x => (mk_ord_toType _).trans_lt (hp x))
      (t.high y).1.ultra _).mpr ((t.fixed (m y)).inner y)
  have hh (x) := t.small.trans_lt (hp x)
  exact ⟨fubini_tcf hr hh W hw ht t.ultra,
    labels_of_fubini_value hr hh hw ht t.ultra⟩

end InfinitaryCombinatorics.PCF
