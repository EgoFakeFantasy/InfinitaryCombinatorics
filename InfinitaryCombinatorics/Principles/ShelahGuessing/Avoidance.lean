import InfinitaryCombinatorics.Principles.ShelahGuessing.Ladders

/-! # Building almost disjoint ladders when G fails

Code all countably infinite subsets once. A stationary set of tests
avoids every earlier code. Close under all codes from each earlier
test to make the intersections of different ladders finite.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal
universe u
variable {X : Type u} {χ : Cardinal.{u}}

def CountableParts (s : Set X) := {t : Set X | t ⊆ s ∧ #t = ℵ₀}

theorem countableParts_bound (s : Set X) : #(CountableParts s) ≤ #s ^ (ℵ₀ : Cardinal.{u}) := by
  classical
  let N := Point (ℵ₀ : Cardinal.{u})
  have eq (t : CountableParts s) : Nonempty (N ≃ t.val) :=
    Cardinal.eq.mp ((mk_ord_toType _).trans t.property.2.symm)
  let e (t : CountableParts s) := Classical.choice (eq t)
  let f (t : CountableParts s) (n : N) : s := ⟨(e t n).val,t.property.1 (e t n).property⟩
  have recover (t : CountableParts s) : range (fun n => (f t n).val) = t.val := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact (e t n).property
    intro h
    obtain ⟨n,hn⟩ := (e t).surjective ⟨x,h⟩
    exact ⟨n,congrArg Subtype.val hn⟩
  have inj : Function.Injective f := by
    intro t u h
    apply Subtype.ext
    exact (recover t).symm.trans (by rw [h]; exact recover u)
  exact (mk_le_of_injective inj).trans_eq
    ((power_def s N).symm.trans (congrArg (#s ^ ·) (mk_ord_toType _)))

private theorem enumerate_all (hc : ℵ₁ ≤ χ)
    (en : Order.succ χ ^ (ℵ₀ : Cardinal.{u}) = Order.succ χ) :
    ∃ (D : Level χ → Set (Level χ)) (code : CountableParts (univ : Set (Level χ)) → Level χ),
      (∀ i, #(D i) = ℵ₀) ∧ ∀ t, D (code t) = t.val := by
  let P := CountableParts (univ : Set (Level χ))
  have size := countableParts_bound (univ : Set (Level χ))
  rw [mk_univ,mk_ord_toType,en] at size
  obtain ⟨e⟩ := (show Nonempty (P ↪ Level χ) from size.trans_eq (mk_ord_toType _).symm)
  have high := (aleph0_lt_aleph_one.le.trans hc).trans (Order.lt_succ χ).le
  obtain ⟨t,ht⟩ := le_mk_iff_exists_set.mp
    (show ℵ₀ ≤ #(Level χ) from high.trans_eq (mk_ord_toType _).symm)
  let base : P := ⟨t,subset_univ t,ht⟩
  let read := Function.extend e id (fun _ => base)
  exact ⟨fun i => (read i).val,e,fun i => (read i).property.2,
    fun p => congrArg Subtype.val (e.injective.extend_apply id (fun _ => base) p)⟩

theorem ladders_of_not_G (hc : ℵ₁ ≤ χ)
    (en : Order.succ χ ^ (ℵ₀ : Cardinal.{u}) = Order.succ χ)
    (small : (ℵ₁ : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ)
    (bad : ¬ G χ) : StrongADLadders χ := by
  classical
  obtain ⟨D,code,count,read⟩ := enumerate_all hc en
  let S := {δ : Level χ | Order.cof (Iio δ) = ℵ₁ ∧
    ∃ A : Set (Level χ), CofinalIn A δ ∧ typeLT A = (ℵ₁ : Cardinal.{u}).ord ∧
      ∀ i < δ, #(D i ∩ A : Set (Level χ)) ≠ ℵ₀}
  have stat : IsStationary S := by
    intro C club
    by_contra no
    apply bad
    refine ⟨D,C,count,club,?_⟩
    intro δ hδ cof A co ty
    by_contra miss
    exact no ⟨δ,⟨cof,A,co,ty,fun i lt eq => miss ⟨i,lt,eq⟩⟩,hδ⟩
  let A (δ : Level χ) := if h : δ ∈ S then Classical.choose h.2 else ∅
  have spec (δ : Level χ) (h : δ ∈ S) :
      CofinalIn (A δ) δ ∧ typeLT (A δ) = (ℵ₁ : Cardinal.{u}).ord ∧
        ∀ i < δ, #(D i ∩ A δ : Set (Level χ)) ≠ ℵ₀ := by
    rw [show A δ = _ from dite_eq_left h]
    exact Classical.choose_spec h.2
  let index (δ : Level χ) (t : CountableParts (A δ)) : Level χ :=
    code ⟨t.val,subset_univ _,t.property.2⟩
  let F (δ : Level χ) := if δ ∈ S then range (index δ) else ∅
  have size (δ : Level χ) : #(F δ) < Order.succ χ := by
    by_cases h : δ ∈ S
    · rw [show F δ = _ from ite_eq_left h]
      have hs := countableParts_bound (A δ)
      rw [size_of_type (spec δ h).2.1] at hs
      exact (mk_range_le.trans hs).trans_lt small
    rw [show F δ = _ from ite_eq_right h]
    exact (Set.finite_empty.lt_aleph0.trans aleph0_lt_aleph_one).trans (hc.trans_lt (Order.lt_succ _))
  have inf := aleph0_lt_aleph_one.le.trans hc
  obtain ⟨B,club,close⟩ := closure_club (isRegular_succ inf)
    (inf.trans_lt (Order.lt_succ _)) F size
  have finite (γ δ : Level χ) (hg : γ ∈ S) (hd : δ ∈ S ∩ B) (lt : γ < δ) :
      (A γ ∩ A δ).Finite := by
    by_contra large
    obtain ⟨t,ht,eq⟩ := le_mk_iff_exists_subset.mp
      (aleph0_le_mk_set.mpr (show (A γ ∩ A δ).Infinite from large))
    let u : CountableParts (A γ) := ⟨t,ht.trans inter_subset_left,eq⟩
    have mem : index γ u ∈ F γ := by
      rw [show F γ = _ from ite_eq_left hg]
      exact mem_range_self u
    have prior := close δ hd.2 γ lt mem
    apply (spec δ hd.1).2.2 _ prior
    have dec : D (index γ u) = t := read _
    rw [dec,inter_eq_self_of_subset_left (ht.trans inter_subset_right)]
    exact eq
  refine ⟨S ∩ B,A,?_,fun δ h => ⟨h.1.1,(spec δ h.1).1,(spec δ h.1).2.1⟩,?_⟩
  · intro C hc'
    obtain ⟨δ,hs,hb,hc''⟩ := stat (club.inter (level_cof inf) hc')
    exact ⟨δ,⟨hs,hb⟩,hc''⟩
  intro γ hg δ hd ne
  rcases ne.lt_or_gt with lt | gt
  · exact finite γ δ hg.1 hd lt
  rw [inter_comm]
  exact finite δ γ hd.1 hg gt

theorem ladders_iff_not_pr (hc : ℵ₁ ≤ χ) (meet : H ℵ₁ χ)
    (en : Order.succ χ ^ (ℵ₀ : Cardinal.{u}) = Order.succ χ)
    (small : (ℵ₁ : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ) :
    StrongADLadders χ ↔ ¬ Pr (Order.succ χ) ℵ₁ := by
  have cont : 2 ^ (ℵ₀ : Cardinal.{u}) < Order.succ χ :=
    (power_le_power_right ((show (2 : Cardinal.{u}) ≤ ℵ₀ by simp).trans aleph0_lt_aleph_one.le)).trans_lt small
  exact ⟨fun h => h.not_pr hc cont,fun no => ladders_of_not_G hc en small
    (fun g => no (g.pr hc meet))⟩

end InfinitaryCombinatorics.ShelahGuessing
