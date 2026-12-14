import InfinitaryCombinatorics.PCF.RevisedPower

/-! Downward density at one exponent, its packing bound, and the
uniform density tail above an uncountable strong limit. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {X Y : Type u} {μ σ κ L : Cardinal.{u}} {P : Set (Set X)}

/-- Every κ-set contains a whole member, itself of size κ. -/
def DenseSubsets (P : Set (Set X)) (κ : Cardinal.{u}) : Prop :=
  (∀ B ∈ P, #B = κ) ∧ ∀ S : Set X, #S = κ → ∃ B ∈ P, B ⊆ S

theorem ExactBound.density (h : ExactBound X κ σ L) (hk : ℵ₀ ≤ κ)
    (hs : σ ≤ κ.ord.cof) : ∃ P : Set (Set X), #P ≤ L ∧ DenseSubsets P κ := by
  obtain ⟨Q,hQ,hq,he⟩ := h
  refine ⟨{B ∈ Q | #B = κ},(mk_le_mk_of_subset (sep_subset _ _)).trans hQ,
    fun _ hb => hb.2,fun S hS => ?_⟩
  obtain ⟨F,hF,hf,hU⟩ := he S hS.le
  have hf' := hf.trans_le hs
  by_contra hn
  have ht (B : F) : #B.val < κ := by
    refine lt_of_le_of_ne (hq _ (hF B.property)) fun hb => hn ⟨_,⟨hF B.property,hb⟩,?_⟩
    rw [← hU]
    exact subset_sUnion_of_mem B.property
  have hlt := (mk_sUnion_le F).trans_lt
    (mul_lt_of_lt hk (hf'.trans_le (Ordinal.cof_ord_le _)) (iSup_lt_of_lt_cof_ord hf' ht))
  exact (hlt.ne (congrArg (fun s : Set X => #s) hU |>.trans hS))

theorem DenseSubsets.ad_bound (h : DenseSubsets P κ) (f : Y → Set X)
    (hc : ∀ y, #(f y) = κ) (hd : Pairwise fun y z => #(↥(f y ∩ f z)) < κ) :
    #Y ≤ #P := by
  choose b hb hsub using fun y => h.2 _ (hc y)
  refine ⟨⟨fun y => ⟨_,hb y⟩,fun y z hyz => ?_⟩⟩
  have hh : b y = b z := congrArg Subtype.val hyz
  by_contra hn
  apply (hd hn).not_ge
  rw [← h.1 _ (hb y)]
  exact mk_le_mk_of_subset (subset_inter (hsub y) (hh ▸ hsub z))

theorem DenseSubsets.base (h : DenseSubsets P κ) (hk : ℵ₀ ≤ κ) (hl : κ ≤ #X) :
    #X ≤ #P := by
  have hprod : #(X × Point κ) ≤ #X := by
    rw [mk_prod, mk_ord_toType, lift_id, lift_id]
    exact (mul_le_mul' le_rfl hl).trans_eq (mul_eq_self (hk.trans hl))
  obtain ⟨e⟩ := hprod
  refine h.ad_bound (fun x => range (fun i : Point κ => e (x,i))) (fun x => ?_) ?_
  · exact (mk_range_eq _ fun _ _ he => congrArg Prod.snd (e.injective he)).trans (mk_ord_toType _)
  · intro x y hxy
    have hem : range (fun i : Point κ => e (x,i)) ∩ range (fun i : Point κ => e (y,i)) = ∅ := by
      refine eq_empty_of_forall_notMem fun _ => ?_
      rintro ⟨⟨i,rfl⟩,⟨j,hj⟩⟩
      exact hxy (congrArg Prod.fst (e.injective hj.symm))
    simpa [hem] using (aleph0_pos.trans_le hk)

theorem DenseSubsets.transfer (h : DenseSubsets P κ) (e : Y ↪ X) :
    ∃ Q : Set (Set Y), #Q ≤ #P ∧ DenseSubsets Q κ := by
  let R := {B ∈ P | B ⊆ range e}
  refine ⟨(fun B => e ⁻¹' B) '' R, mk_image_le.trans (mk_le_mk_of_subset (sep_subset _ _)),?_,?_⟩
  · rintro _ ⟨B,⟨hb,hr⟩,rfl⟩
    rw [← mk_image_eq e.injective, image_preimage_eq_of_subset hr]
    exact h.1 _ hb
  · intro S hS
    obtain ⟨B,hb,hs⟩ := h.2 (e '' S) ((mk_image_eq e.injective).trans hS)
    refine ⟨_, mem_image_of_mem _ (show B ∈ R from ⟨hb,hs.trans (image_subset_range _ _)⟩),?_⟩
    exact (preimage_mono hs).trans (preimage_image_eq _ e.injective).subset

/-- One threshold works even for singular exponents of high enough cofinality. -/
theorem revised_density (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ #X) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ.ord.cof → κ < μ →
      ∃ P : Set (Set X), #P = #X ∧ DenseSubsets P κ := by
  obtain ⟨σ,hσ,hs,h⟩ := revised_gch_exact hm hu hl
  refine ⟨σ,hσ,hs,fun κ hc hk => ?_⟩
  have hk' := hc.trans (Ordinal.cof_ord_le _)
  obtain ⟨P,hp,hd⟩ := (h κ hk' hk).density (hs.le.trans hk') hc
  exact ⟨P,le_antisymm hp (hd.base (hs.le.trans hk') (hk.le.trans hl)),hd⟩

/-- Abraham–Magidor, Cardinal Arithmetic, (I.49), in the general strong-limit form. -/
theorem regular_density (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ #X) :
    ∃ σ < μ, ℵ₀ < σ ∧ σ.IsRegular ∧ ∃ P : Set (Set X), #P = #X ∧ DenseSubsets P σ := by
  obtain ⟨σ,hσ,hs,h⟩ := revised_density hm hu hl
  have hlt := hm.isSuccLimit.succ_lt hσ
  have hr := isRegular_succ hs.le
  exact ⟨_,hlt,hs.trans (Order.lt_succ _),hr,h _ (by rw [hr.cof_ord]; exact Order.le_succ _) hlt⟩

theorem revised_ad_bound (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ #X) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ.ord.cof → κ < μ → ∀ (Y : Type u) (f : Y → Set X),
      (∀ y, #(f y) = κ) → (Pairwise fun y z => #(↥(f y ∩ f z)) < κ) → #Y ≤ #X := by
  obtain ⟨σ,hσ,hs,h⟩ := revised_density hm hu hl
  refine ⟨σ,hσ,hs,fun κ hc hk Y f hf hp => ?_⟩
  obtain ⟨P,hp',hd⟩ := h κ hc hk
  exact (hd.ad_bound f hf hp).trans_eq hp'

end InfinitaryCombinatorics.PCF
