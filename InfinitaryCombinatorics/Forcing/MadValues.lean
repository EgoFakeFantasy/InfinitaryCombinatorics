import InfinitaryCombinatorics.Forcing.SubsetSchedule
import InfinitaryCombinatorics.Forcing.SmallCCC
import InfinitaryCombinatorics.Forcing.MadExtension
import InfinitaryCombinatorics.Forcing.RandomSeparation

/-! A matching upper bound when local representatives can be scheduled
in 𝔟 steps. The recursion uses the initial ordinal, with no regularity
assumption on the schedule. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open MadConstruction MADTheory

variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal}

theorem mad_of_bounding_scheduled [Nontrivial B]
    (bound : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (unc : ℵ₀ < κ) (schedule : SubsetSchedule (B := B) InfiniteName κ) : MADValue B κ := by
  classical
  obtain ⟨U,hu,count⟩ := countable_seed
  letI : Infinite U := infinite_coe_iff.mpr hu.1
  have small : #U < κ := (le_aleph0_iff_set_countable.mpr count).trans_lt unc
  let seed (u : U) := checkSubset B u.val
  have initial : ADNames seed := ground_ad hu.2
  let J := κ.ord.ToType
  have size : #J = κ := mk_ord_toType _
  obtain ⟨target,validTarget,read⟩ := schedule
  have sm (i : J) : #(U ⊕ Iio i) < κ := by
    rw [mk_sum,lift_id,lift_id]
    exact add_lt_of_lt unc.le small
      ((mk_Iio_lt i (by rw [size]; exact (Ordinal.type_toType _).symm)).trans_eq size)
  let build (i : J) (v : ∀ j, j < i → ℕ → B) :=
    (extend bound inferInstance (sm i) (Sum.elim seed (fun j => v j j.property))
      (target i)).choose
  let f : J → ℕ → B := wellFounded_lt.fix build
  have step (i : J) (ad : ADNames (earlier seed f i)) :
      InfiniteName (f i) ∧ (∀ j, infiniteValue (f i ⊓ earlier seed f i j) = ⊥) ∧
      infiniteValue (target i) ⊓
        (⨅ j, (infiniteValue (target i ⊓ earlier seed f i j))ᶜ) ≤
          infiniteValue (target i ⊓ f i) := by
    have eq : f i = build i (fun j _ => f j) := wellFounded_lt.fix_eq _ i
    rw [eq]
    exact (extend bound inferInstance (sm i) (earlier seed f i) (target i)).choose_spec ad
  have before (i : J) : ADNames (earlier seed f i) := by
    refine wellFounded_lt.induction (C := fun i : J => ADNames (earlier seed f i))
      i (fun i ih => ?_)
    refine assemble seed (fun j : Iio i => f j.val) initial fun j => ?_
    have a := step j.val (ih j.val j.property)
    refine ⟨a.1,?_⟩
    rintro (u|k)
    · exact a.2.1 (Sum.inl u)
    exact a.2.1 (Sum.inr ⟨k.val.val,k.property⟩)
  have valid : ADNames (Sum.elim seed f) :=
    assemble seed f initial (fun i => ⟨(step i (before i)).1,(step i (before i)).2.1⟩)
  refine ⟨⟨U ⊕ J,Sum.elim seed f,inferInstance,?_,valid,fun v hv => ?_⟩,
    fun _ hJ lt _ ad => ad.escape_of_bounding bound hJ lt⟩
  · rw [mk_sum,lift_id,lift_id,size,Cardinal.add_eq_right unc.le small.le]
  refine schedule_test read
    (fun x => ⨅ j, (infiniteValue (x ⊓ Sum.elim seed f j))ᶜ) ?_ v hv (fun i => ?_)
  · intro q x y eq
    exact AgreeOn.meet fun j => (AgreeOn.meet fun _ => AgreeOn.join fun n =>
      AgreeOn.join fun _ => (eq n).inf (AgreeOn.refl q (Sum.elim seed f j n))).compl
  let p := ⨅ j, (infiniteValue (target i ⊓ Sum.elim seed f j))ᶜ
  have le : p ≤ infiniteValue (target i ⊓ f i) := by
    refine le_trans (le_inf (le_top.trans (infiniteValue_iff.mpr (validTarget i)).ge)
      (le_iInf fun j => ?_)) (step i (before i)).2.2
    rcases j with u | j
    · exact iInf_le _ (Sum.inl u)
    exact iInf_le _ (Sum.inr j.val)
  have miss : p ≤ (infiniteValue (target i ⊓ f i))ᶜ := iInf_le _ (Sum.inr i)
  exact bot_unique ((le_inf le miss).trans inf_compl_eq_bot.le)

theorem mad_of_bounding [Nontrivial B]
    (bound : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (unc : ℵ₀ < κ) (cnt : #(ℕ → B) ≤ κ) : MADValue B κ :=
  mad_of_bounding_scheduled bound unc
    (SubsetSchedule.of_global cnt ⟨⊤,fun k => top_unique (le_iSup_of_le k (le_iSup_of_le le_rfl le_rfl))⟩)

theorem bounding_le_madValue [Nontrivial B] {μ : Cardinal}
    (bound : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (mad : MADValue B μ) : κ ≤ μ := by
  by_contra! lt
  obtain ⟨⟨J,f,inf,size,ad,maximal⟩,_⟩ := mad
  obtain ⟨v,hv,miss⟩ := ad.escape_of_bounding bound inf (size.trans_lt lt)
  have full : (⨅ j, (infiniteValue (v ⊓ f j))ᶜ) = ⊤ :=
    top_unique (le_iInf fun j => by rw [miss j,compl_bot])
  exact top_ne_bot (full.symm.trans (maximal _ hv))

theorem CCC.mad_ch {P : Type} [Preorder P] [Nonempty P] (cc : CCC P)
    (small : #P ≤ 𝔠) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : MADValue (Completion P) ℵ₁ := by
  have le : #P + 1 ≤ 𝔠 :=
    (add_le_add small one_le_aleph0).trans_eq continuum_add_aleph0
  have cnt : #(Completion P) ≤ 𝔠 :=
    cc.size.trans ((power_le_power_right le).trans_eq continuum_power_aleph0)
  exact mad_of_bounding (cc.ch_values small ch).1 aleph0_lt_aleph_one
    ((count_sequences cnt continuum_power_aleph0).trans_eq ch)

namespace Random.Product

theorem mad {I : Type} (eq : #I = 𝔠) (bc : boundingNumber = 𝔠) :
    MADValue (Algebra I) 𝔠 := by
  have big := aleph_one_le_continuum.trans eq.ge
  have pow : #I ^ ℵ₀ = #I := by rw [eq,continuum_power_aleph0]
  obtain ⟨nt,b,_⟩ := values (prob I)
  rw [bc] at b
  exact mad_of_bounding b aleph0_lt_continuum ((continuum big pow).2.trans_eq eq)

theorem mad_separation (bc : boundingNumber = 𝔠) (large : ℵ₁ < (𝔠 : Cardinal.{0})) :
    ∃ I : Type, #I = 𝔠 ∧ ℵ₁ < #I ∧ Nontrivial (Algebra I) ∧
      ChainCondition ℵ₁ (Algebra I) ∧
      (∀ i j : I, i ≠ j →
        (⨆ n, (real i n ⊓ (real j n)ᶜ) ⊔ (real j n ⊓ (real i n)ᶜ)) = ⊤) ∧
      #(ℕ → Algebra I) ≤ #I ∧
      DominatingValue InfiniteName (fun _ => True) (splits (B := Algebra I)) ℵ₁ ∧
      BoundingValue PartitionName PartitionName (leStar (B := Algebra I)) #I ∧
      MADValue (Algebra I) #I := by
  let I := Set ℕ
  have eq : #I = 𝔠 := by simp only [I,mk_set,mk_nat,two_power_aleph0]
  have big := large.trans_eq eq.symm
  have pow : #I ^ ℵ₀ = #I := by rw [eq,continuum_power_aleph0]
  obtain ⟨nt,b,_⟩ := values (prob I)
  rw [bc,← eq] at b
  exact ⟨I,eq,big,nt,(ccc _).completion,(continuum big.le pow).1,
    (continuum big.le pow).2,splitting big.le,b,eq.symm ▸ mad eq bc⟩

end Random.Product

end InfinitaryCombinatorics.Forcing
