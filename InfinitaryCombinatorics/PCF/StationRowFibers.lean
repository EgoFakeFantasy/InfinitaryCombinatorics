import InfinitaryCombinatorics.PCF.CountableSiteRows

/-!
# A single ladder coordinate has cofinally many stationary fibers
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

theorem cofinal_station_fibers (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary E) (c : Point δ → ℕ → Point δ)
    (hl : ∀ j ∈ E, ∀ n, c j n < j) (hc : ∀ j ∈ E, ∀ y < j, ∃ n, y ≤ c j n) :
    ∃ n : ℕ, IsCofinal {t | PcfProject.Stationary {j ∈ E | c j n = t}} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have aux (y : Point δ) : ∃ n, ∃ t, y ≤ t ∧ PcfProject.Stationary {j ∈ E | c j n = t} := by
    obtain ⟨y',hy⟩ := exists_gt y
    have hY := stationary_inter_isClub hcf hs (isClub_Ici y')
    obtain ⟨n,S,hS,hs',hn⟩ := station_constant_nat hd hu hY (fun j n => y ≤ c j n)
      (fun j hj => hc j hj.1 y (hy.trans_le hj.2))
    obtain ⟨t,T,hT,ht,he⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
      hcf (smallInitialSegments_ord_toType_of_isRegular hd) hs'
      (f := fun j => c j n) (fun j hj => hl j (hS hj).1 n)
    obtain ⟨j,hj⟩ := stationary_nonempty ht
    exact ⟨n,t,(hn j (hT hj)).trans_eq (he hj),stationary_mono
      (fun _ h' => ⟨(hS (hT h')).1,he h'⟩) ht⟩
  obtain ⟨n,T,_,ht,he⟩ := station_constant_nat hd hu (isClub_stationary hcf IsClub.univ)
    (fun y n => ∃ t, y ≤ t ∧ PcfProject.Stationary {j ∈ E | c j n = t}) (fun j _ => aux j)
  refine ⟨n,?_⟩
  intro y
  obtain ⟨z,hz,hy⟩ := stationary_isCofinal ht y
  obtain ⟨t,hzt,h⟩ := he z hz
  exact ⟨t,h,hy.trans hzt⟩

end InfinitaryCombinatorics.PCF
