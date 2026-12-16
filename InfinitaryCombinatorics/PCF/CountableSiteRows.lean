import InfinitaryCombinatorics.PCF.EscapeColor

/-!
# Read a countable cofinal family at each chosen station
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

theorem site_sequence (hj : Order.cof (Iio j) = ℵ₀) :
    ∃ c : ℕ → Point δ, (∀ n, c n < j) ∧ ∀ y < j, ∃ n, y ≤ c n := by
  obtain ⟨A,hA,hc⟩ := Order.exists_cof_eq (Iio j)
  have ha : #A = ℵ₀ := hc.trans hj
  letI := mk_ne_zero_iff.mp (ha.trans_ne aleph0_pos.ne')
  letI := mk_le_aleph0_iff.mp ha.le
  obtain ⟨f,hf⟩ := exists_surjective_nat A
  refine ⟨fun n => (f n).val.val,fun n => (f n).val.property,?_⟩
  intro y hy
  obtain ⟨t,ht,hyt⟩ := hA ⟨y,hy⟩
  obtain ⟨n,hn⟩ := hf ⟨t,ht⟩
  exact ⟨n,by dsimp only; rw [hn]; exact hyt⟩

theorem station_constant_nat (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (A : Point δ → ℕ → Prop)
    (hA : ∀ j ∈ E, ∃ n, A j n) :
    ∃ n, ∃ T ⊆ E, PcfProject.Stationary T ∧ ∀ j ∈ T, A j n := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose! f hf using hA
  obtain ⟨n,T,hT,ht,he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω f hs
  exact ⟨n,T,hT,ht,fun j hj => (show f j = n from he hj) ▸ hf j (hT hj)⟩

end InfinitaryCombinatorics.PCF
