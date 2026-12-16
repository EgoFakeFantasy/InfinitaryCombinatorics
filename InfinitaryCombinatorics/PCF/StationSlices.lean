import InfinitaryCombinatorics.PCF.StationRowFibers

/-!
# Choose disjoint genuine stationary subtraces at countable-cofinal sites
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem disjoint_station_slices (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (he : ∀ j ∈ E, Order.cof (Iio j) = ℵ₀) :
    ∃ S : ℕ → Set (Point δ), (∀ n, S n ⊆ E) ∧ (∀ n, PcfProject.Stationary (S n)) ∧
      ∀ j n m, j ∈ S n → j ∈ S m → n = m := by
  classical
  letI := point_nonempty hd
  choose! c hl hc using fun j hj => site_sequence (he j hj)
  obtain ⟨n,hn⟩ := cofinal_station_fibers hd hu hs c hl hc
  let A := {t | PcfProject.Stationary {j ∈ E | c j n = t}}
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  haveI : Infinite A := aleph0_le_mk_iff.mp (hu.le.trans (hco.symm.trans_le (Order.cof_le hn)))
  let e : ℕ ↪ A := Infinite.natEmbedding A
  refine ⟨fun m => {j ∈ E | c j n = (e m).val},fun _ _ hj => hj.1,
    fun m => (e m).property,?_⟩
  exact fun _ _ _ h h' => e.injective (Subtype.ext (h.2.symm.trans h'.2))

end InfinitaryCombinatorics.PCF
