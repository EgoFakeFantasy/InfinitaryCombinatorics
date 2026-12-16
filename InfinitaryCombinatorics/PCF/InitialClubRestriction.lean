import InfinitaryCombinatorics.PCF.TerminalLawSplit

/-!
# Restricting the original club at its true accumulation cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
theorem initial_club_at_accumulation (hA : IsClub A) (ha : i ∈ StrictLimitPoints A) :
    IsClub {j : Iio i | j.val ∈ A} := by
  let e (x : Iio i) := x.val
  have hm : StrictMono e := fun _ _ h => h
  constructor
  · intro S hS hn _ z hl
    change e z ∈ A
    have hsub : e '' S ⊆ A := image_subset_iff.mpr hS
    have hd : DirectedOn (· ≤ ·) (e '' S) := by
      intro p hp q hq
      rcases le_total p q with h|h
      · exact ⟨q,hq,h,le_rfl⟩
      exact ⟨p,hp,le_rfl,h⟩
    refine hA.dirSupClosed hsub (hn.image _) hd ?_
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact hm.monotone (hl.1 hx)
    intro b hb
    by_contra! h
    let t : Iio i := ⟨b,lt_trans (show b < z.val from h) z.property⟩
    exact (show t < z from h).not_ge (hl.2 (show t ∈ upperBounds S from
      fun x hx => hb (mem_image_of_mem e hx)))
  intro j
  obtain ⟨x,hx,hj,hl⟩ := ha.2 _ j.property
  exact ⟨⟨x,hl⟩,hx,hj.le⟩

theorem aleph0_le_cof_initial (ha : i ∈ StrictLimitPoints A) :
    ℵ₀ ≤ Order.cof (Iio i) := by
  letI : Nonempty (Iio i) := ⟨⟨ha.1.choose,ha.1.choose_spec⟩⟩
  letI : NoMaxOrder (Iio i) := ⟨fun y => by
    obtain ⟨z,_,hy,hz⟩ := ha.2 _ y.property
    exact ⟨⟨z,hz⟩,hy⟩⟩
  exact Order.aleph0_le_cof

end InfinitaryCombinatorics.PCF
