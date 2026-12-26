import InfinitaryCombinatorics.StrongGuessing.Exclusions
import InfinitaryCombinatorics.PCF.RowCut

/-! # Coding answers to simultaneous tests

CH at κ is used precisely to code a κ × κ × κ array of ordinals
below κ⁺ by one ordinal below κ⁺. Pass to a club closed under
both the choice of codes and the values of all answers.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


abbrev Book (κ : Cardinal.{u}) :=
  Height κ → Index κ → Index κ → Index κ → Height κ

theorem book_exists (hk : ℵ₀ ≤ κ) (ch : 2 ^ κ = Order.succ κ) :
    ∃ b : Book κ, Function.Surjective b := by
  have eq : (Order.succ κ) ^ κ = Order.succ κ := by
    rw [← ch,← Cardinal.power_mul,mul_eq_self hk]
  have card : #(Height κ) = #(Index κ → Index κ → Index κ → Height κ) := by
    simp only [mk_arrow,Cardinal.lift_id,index_card,eq]
  obtain ⟨e⟩ := Cardinal.eq.mp card
  exact ⟨e,e.surjective⟩

theorem book_club (hk : ℵ₀ ≤ κ) {b : Book κ} (surj : Function.Surjective b)
    (a : Index κ → Index κ → Targets κ (Height κ)) :
    ∃ (g : Height κ → Height κ) (D : Set (Height κ)), IsClub D ∧
      (∀ y ∈ D, ∀ x < y, g x < y) ∧
      (∀ j t, D ⊆ (a j t).club) ∧
      ∀ y ∈ D, ∀ x < y, ∀ j t i,
        b (g x) j t i ∈ (a j t).sets i ∧ x < b (g x) j t i ∧ b (g x) j t i < y := by
  let _inst := Cardinal.noMaxOrder (hk.trans (Order.le_succ _))
  have ex (x : Height κ) (j t i : Index κ) : ∃ y ∈ (a j t).sets i, x < y := by
    obtain ⟨u,l⟩ := exists_gt x
    obtain ⟨y,m,d⟩ := (a j t).cofinal i u
    exact ⟨y,m,l.trans_le d⟩
  choose f mem hi using ex
  choose g decode using fun x => surj (f x)
  have closed := PCF.club_closed_below (isRegular_succ hk) (hk.trans_lt (Order.lt_succ _))
  obtain ⟨G,cg,low⟩ := closed g
  choose F cf up using fun j t i => closed (fun x => f x j t i)
  let D := G ∩ (⋂ j, ⋂ t, (a j t).club) ∩ (⋂ j, ⋂ t, ⋂ i, F j t i)
  have h := (index_card κ).le
  have c : IsClub D := IsClub.inter (height_unc hk)
    (IsClub.inter (height_unc hk) cg (height_inter hk h (fun j =>
      height_inter hk h (fun t => (a j t).closed))))
    (height_inter hk h (fun j => height_inter hk h (fun t => height_inter hk h (cf j t))))
  refine ⟨g,D,c,fun y m => low y m.1.1,fun j t _ m => ?_,?_⟩
  · exact mem_iInter.mp (mem_iInter.mp m.1.2 j) t
  intro y m x l j t i
  rw [decode x]
  exact ⟨mem _ _ _ _,hi _ _ _ _,up j t i y
    (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp m.2 j) t) i) x l⟩


end InfinitaryCombinatorics.StrongGuessing
