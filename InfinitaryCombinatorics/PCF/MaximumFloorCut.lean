import InfinitaryCombinatorics.PCF.FloorImageCap

/-!
# An actual tail cofinality at the rightmost active ordinal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F G : ℕ → Set (Point δ)} {y z : Point δ → ℕ → Point δ} {Z L : Set ℕ}
  {H : Ideal (Point δ × ℕ)} {W : Point δ × ℕ → Ideal (Point δ)} {c : Point δ × ℕ → Cardinal.{u}}
  {L' : Set (Point δ × ℕ)} {b' : Point δ × ℕ → Cardinal.{u}} {N : ℕ}
  {y' : Point δ × ℕ → Point δ} {α β ρ : Point δ}
theorem RightmostCut.at_tail {a : Point δ → Cardinal.{u}}
    (h : RightmostCut a A τ β) (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (ht : τ.IsRegular) (hi : i < β) :
    AtTail a A β τ := by
  classical
  have hlim := h.unbounded hr hi
  let J := cutWindow (A ∩ Iio β) β hlim.1
  have hh : J.IsProper := by
    rintro ⟨t,ht',he⟩
    obtain ⟨z,hz,htz,hz'⟩ := hlim.2 _ ht'
    exact he z ⟨hz,hz'⟩ htz trivial
  obtain ⟨V,hV,hl⟩ := exists_ultrafilterDual_ideal_extending J hh
  have hvr := (cutWindow.law hV hl (C := A) Subset.rfl).1
  have aux (j : Point δ) : ∃ D : Ideal (Point δ), D.IsUltrafilterDual ∧
      HasTrueCofinality (frame a D) (length τ) ∧
      (j < β → D.Eventually ((A ∩ Iio β) ∩ Ioi j : Set (Point δ))) := by
    by_cases hj : j < β
    · obtain ⟨D,hd,he,hv⟩ := h.active _ hj
      exact ⟨D,hd,hv,fun _ => (hd.small_or_compl_small _).resolve_left he⟩
    obtain ⟨D,hd,_,hv⟩ := h.active _ hi
    exact ⟨D,hd,hv,fun hn => (hj hn).elim⟩
  choose D hD hv ha using aux
  have hlo : #(Point δ) < τ := by
    obtain ⟨x,_,hx⟩ := (h.active _ hi).lower hr
    exact (hp x).trans_le hx
  refine ⟨V.fubini D,⟨hV.fubini D hD,?_,?_⟩,
    fubini_tcf hr hp D hD hv hV (constant_tcf ht hlo hV.1)⟩
  · exact (Ideal.fubini_eventually_iff V D _).mpr
      (V.eventually_mono hvr.sites fun t ht' =>
        (D t).eventually_mono (ha t ht'.2) fun _ hx => hx.1)
  intro j hj
  exact (Ideal.fubini_eventually_iff V D _).mpr
    (V.eventually_mono (V.eventually_and hvr.sites (hvr.finalSeg j hj)) fun t ht' =>
      (D t).eventually_mono (ha t ht'.1.2) fun _ hx => ht'.2.trans (mem_Ioi.mp hx.2))

end InfinitaryCombinatorics.PCF
