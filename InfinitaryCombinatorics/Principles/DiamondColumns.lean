import InfinitaryCombinatorics.Principles.Diamond

/-!
# Simultaneous guesses with a single diamond sequence

At a correct point δ, every column indexed below δ recovers its own
target's initial segment. This lets different columns specify a club,
a stationary cell and an independent subset of the ambient order.
-/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] [Infinite X] [NoMaxOrder X]
  {S : Set X}

theorem DiamondOn.columns (hd : DiamondOn S) (hc : Order.cof X ≠ ℵ₀)
    (small : ∀ x : X, #(Iic x) < Order.cof X) :
    ∃ d : X → X → Set X, (∀ i δ, d i δ ⊆ Iio δ) ∧
      ∀ A : X → Set X, Stationary {δ ∈ S | ∀ i < δ, d i δ = A i ∩ Iio δ} := by
  classical
  obtain ⟨r,_,guess⟩ := hd
  obtain ⟨e⟩ := Cardinal.eq.mp (show #(X × X) = #X from
    by rw [mk_prod,lift_id,mul_eq_self (aleph0_le_mk X)])
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc
    (alpha := X) (fun x => by simpa using small x)
  choose up hup using fun x : X => exists_gt x
  have closed := diag (fun i => PcfProject.DiagonalInter (fun y => Ici (up (e (i,y)))))
    (fun i => diag _ (fun y => PcfProject.isClub_Ici _))
  let d (i δ) := {y | y < δ ∧ e (i,y) ∈ r δ}
  refine ⟨d,fun _ _ _ h => h.1,fun A => ?_⟩
  let code := e '' {p : X × X | p.2 ∈ A p.1}
  apply ((guess code).inter_club closed hc).mono
  rintro δ ⟨⟨hδ,he⟩,hcl⟩
  refine ⟨hδ,fun i hi => ?_⟩
  ext y
  change (y < δ ∧ e (i,y) ∈ r δ) ↔ y ∈ A i ∧ y < δ
  have pair : e (i,y) ∈ code ↔ y ∈ A i := e.injective.mem_set_image
  by_cases hy : y < δ
  · have lt := (hup (e (i,y))).trans_le (hcl i hi y hy)
    simp only [he,mem_inter_iff,mem_Iio,pair,lt,hy,true_and,and_true]
  simp [hy]

end InfinitaryCombinatorics
