import InfinitaryCombinatorics.PCF.AboveTraceScreen

/-!
# Any stationary subtrace can be kept above a prescribed finite top band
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

theorem AboveGlobalOmega.refine {hd : δ.IsRegular}
    (h : CutRowData k μ G C) (p₀ : AboveGlobalOmega k μ E hd h.uncountable)
    (ht : T ⊆ E) (hs : PcfProject.Stationary T) (b : ℕ) :
    ∃ S ⊆ T, PcfProject.Stationary S ∧
      ∃ d, ∀ j ∈ S, ∀ n ≥ d, aboveFiniteBand G μ b (j,n+1) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨D,hD,hx⟩ := p₀.clear h
  choose f hf using fun j => h.hat_list j b
  obtain ⟨d,S,hS,hstat,he⟩ := exists_stationary_eqOn_const_of_small_codomain
    hcf hω f (stationary_inter_isClub hcf hs hD)
  refine ⟨S,hS.trans inter_subset_left,hstat,d,?_⟩
  intro j hj n hn r hr
  exact fun hh => hx j ⟨ht (hS hj).1,(hS hj).2⟩ r
    ((hf j n ((show f j = d from he hj).trans_le hn) r hr).mp hh)

end InfinitaryCombinatorics.PCF
