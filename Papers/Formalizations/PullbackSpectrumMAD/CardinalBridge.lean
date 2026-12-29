import Formalizations.PullbackSpectrumMAD.Profiles
import Formalizations.PullbackSpectrumMAD.IndexGlobal
import Formalizations.PullbackSpectrumMAD.Support

namespace PullbackSpectrumMAD
open Set Cardinal
open scoped Cardinal

theorem realCode_card : #RealCode = (𝔠 : Cardinal) := by
  simp [RealCode,Cardinal.two_power_aleph0]

theorem infinite_to_infHits {I L : Type} {t : I → ℕ → L} {i : I} {D : Set L}
    (h : {n | t i n ∈ D}.Infinite) : InfHits t i D := by
  intro k
  obtain ⟨n,hn,hnot⟩ := h.exists_notMem_finite (finite_Iio k)
  exact ⟨n,not_lt.mp hnot,hn⟩

theorem card_preimage_restrict {X Y : Type} {f : X → Y} {A : Set X} {B : Set Y}
    (hf : InjOn f A) (h : MapsTo f A B) : #A ≤ #B :=
  Cardinal.mk_le_of_injective (f := fun a : A => ⟨f a,h a.property⟩)
    (fun a b e => Subtype.ext (hf a.property b.property (congrArg Subtype.val e)))

namespace OuterData
variable {I L : Type} {label : L ↪ RealCode} {seed : I ↪ RealCode} {t : I → ℤ → L}
    (O : OuterData label seed t) (eS : Source ≃ ℕ) (eT : Target ≃ ℕ)

theorem Acard : #(O.A eS eT) = (𝔠 : Cardinal) := by
  apply le_antisymm
  · have h : #Outer = ℵ₀ := Cardinal.mk_congr (Classical.choice (inferInstance : Nonempty (Outer ≃ ℕ))) |>.trans Cardinal.mk_nat
    exact (Cardinal.mk_set_le (O.A eS eT)).trans (by rw [Cardinal.mk_set,h,Cardinal.two_power_aleph0])
  · rw [← realCode_card]
    exact Cardinal.mk_le_of_injective (O.constantActor_inj eS eT)

noncomputable def LabelPool (D : Set (O.A eS eT)) : Set L := O.labActor eS eT ⁻¹' D

theorem labelPool_card (D : Set (O.A eS eT)) : #(O.LabelPool eS eT D) ≤ #D :=
  card_preimage_restrict (O.labActor_inj eS eT).injOn (fun _ hx => hx)

theorem profile_upper (hl : Infinite L)
    (hT : ∀ D : Set L, ℵ₀ ≤ #D →
      #{a : I × ℤ | InfHits (shiftEntry t) a D} ≤ spectrumF (#D))
    (D : Set (O.A eS eT)) (hD : ℵ₀≤#D) :
    #(InfiniteHits (O.R eS eT) D) ≤ spectrumF (#D) := by
  classical
  let DP := O.LabelPool eS eT D
  let κ := max ℵ₀ (#DP)
  have hκ : ℵ₀≤κ := le_max_left _ _
  have hκD : κ≤#D := max_le hD (O.labelPool_card eS eT D)
  have hκL : κ≤#L := max_le (Cardinal.aleph0_le_mk_iff.mpr hl) (Cardinal.mk_set_le DP)
  obtain ⟨E,hE,hEc⟩ := enlarge_card hκ (le_max_right _ _) hκL
  let J : Set (I × ℤ) := {z | InfHits (shiftEntry t) z E}
  let N : ℕ → Set (O.A eS eT) := fun n => O.GoodAt eS eT n ∩ (O.R eS eT).π n ⁻¹' D
  have hN (n) : #(N n) ≤ #D :=
    card_preimage_restrict (fun _ hx _ hy e => O.goodInj eS eT n hx.1 hy.1 e) (fun _ hx => hx.2)
  have hJ : #(O.designated eS eT '' J) ≤ spectrumF (#D) := by
    rw [Cardinal.mk_image_eq (O.designated_inj eS eT)]
    exact (hT E (hEc.symm ▸ hκ)).trans (spectrumF_mono (hEc ▸ hκD))
  have hUN : #(⋃ n, N n) ≤ #D := mk_countableUnion_le hD hN
  have hSub : InfiniteHits (O.R eS eT) D ⊆ O.designated eS eT '' J ∪ ⋃ n, N n := by
    intro a ha
    by_cases hd : a ∈ range (O.designated eS eT)
    · obtain ⟨z,rfl⟩ := hd
      left
      refine ⟨z,?_,rfl⟩
      intro k
      obtain ⟨n,hn,hnot⟩ := ha.exists_notMem_finite (finite_Iio k)
      have hnn : k≤n := not_lt.mp hnot
      have hhit : (O.R eS eT).π n (O.designated eS eT z) ∈ D := hn
      rw [O.designated_label eS eT z n] at hhit
      exact ⟨n,hnn,hE hhit⟩
    · obtain ⟨k,hk⟩ := O.eventually_good eS eT hd
      obtain ⟨n,hn,hnot⟩ := ha.exists_notMem_finite (finite_Iio k)
      exact Or.inr (mem_iUnion.mpr ⟨n,hk n (not_lt.mp hnot),hn⟩)
  refine (Cardinal.mk_le_mk_of_subset hSub).trans ((Cardinal.mk_union_le _ _).trans ?_)
  exact (add_le_add hJ (hUN.trans (le_spectrumF _))).trans_eq
    (Cardinal.add_eq_self (hD.trans (le_spectrumF _)))

theorem profile_distinct
    (hT : ∀ a b : I×ℤ, a≠b → ∃ N : ℕ, ∀ n≥N, shiftEntry t a n ≠ shiftEntry t b n) :
    ∀ a b : O.A eS eT, a≠b → ∃ N : ℕ, ∀ n≥N, (O.R eS eT).π n a ≠ (O.R eS eT).π n b := by
  intro a b hab
  by_cases ha : a ∈ range (O.designated eS eT) <;> by_cases hb : b ∈ range (O.designated eS eT)
  · obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    obtain ⟨N,hN⟩ := hT x y (fun h => hab (congrArg _ h))
    exact ⟨N,fun n hn e => hN n hn (O.labActor_inj eS eT (by
      rwa [O.designated_label eS eT,O.designated_label eS eT] at e))⟩
  · obtain ⟨x,rfl⟩ := ha
    obtain ⟨N,hN⟩ := O.eventually_good eS eT hb
    refine ⟨N,?_⟩
    intro n hn e
    rw [O.designated_label eS eT] at e
    exact O.goodAvoid eS eT n (hN n hn) _ e.symm
  · obtain ⟨y,rfl⟩ := hb
    obtain ⟨N,hN⟩ := O.eventually_good eS eT ha
    refine ⟨N,?_⟩
    intro n hn e
    rw [O.designated_label eS eT] at e
    exact O.goodAvoid eS eT n (hN n hn) _ e
  · obtain ⟨N,hN⟩ := O.eventually_good eS eT ha
    obtain ⟨M,hM⟩ := O.eventually_good eS eT hb
    exact ⟨max N M,fun n hn e => hab (O.goodInj eS eT n
      (hN n ((le_max_left _ _).trans hn)) (hM n ((le_max_right _ _).trans hn)) e)⟩

theorem profile_finiteCommon {l : L}
    (hT : ∀ F : Finset ℕ, (𝔠 : Cardinal)≤#{i : I | ∀ n∈F,t i (n:ℤ)=l}) :
    ∀ F : Finset ℕ, (𝔠 : Cardinal)≤#{a : O.A eS eT | ∀ n∈F,(O.R eS eT).π n a = O.labActor eS eT l} := by
  intro F
  refine (hT F).trans (card_preimage_restrict (f := fun i : I => O.designated eS eT (i,0)) ?_ ?_)
  · exact (fun a _ b _ h => congrArg Prod.fst (O.designated_inj eS eT h))
  · intro i hi n hn
    rw [O.designated_label eS eT]
    simp [hi n hn]

theorem profile_lower_self {θ : Cardinal} (hθ : ℵ₀≤θ) (hc : θ≤𝔠) :
    ∃ D : Set (O.A eS eT), #D=θ ∧ θ≤#(AllHits (O.R eS eT) D) := by
  obtain ⟨X,_,hX⟩ := enlarge_card (L:=RealCode) (A:=∅) hθ (by simp) (hc.trans_eq realCode_card.symm)
  let D := O.constantLabel eS eT '' X
  refine ⟨D,(Cardinal.mk_image_eq (O.constantLabel_inj eS eT)).trans hX,?_⟩
  rw [← hX]
  apply card_preimage_restrict (f := O.constantActor eS eT) (O.constantActor_inj eS eT).injOn
  intro x hx n
  rw [O.constant_labels eS eT]
  exact ⟨x,hx,rfl⟩

theorem profile_lower_jump {θ : Cardinal} (hθ : ℵ₀≤θ)
    (hc : θ≤𝔠) (J : Set L) (hJ : #J≤θ)
    (hrows : Order.succ θ≤#{i : I | ∀ n : ℕ, t i (n:ℤ)∈J}) :
    ∃ D : Set (O.A eS eT), #D=θ ∧ Order.succ θ≤#(AllHits (O.R eS eT) D) := by
  obtain ⟨D,hD,hDc⟩ := enlarge_card (A := O.labActor eS eT '' J) hθ
    (by rw [Cardinal.mk_image_eq (O.labActor_inj eS eT)]; exact hJ) (hc.trans_eq (O.Acard eS eT).symm)
  refine ⟨D,hDc,hrows.trans ?_⟩
  refine card_preimage_restrict (f := fun i : I => O.designated eS eT (i,0)) ?_ ?_
  · exact fun _ _ _ _ h => congrArg Prod.fst (O.designated_inj eS eT h)
  · intro i hi n
    rw [O.designated_label eS eT]
    exact hD ⟨_,by simpa using hi n,rfl⟩

theorem profile_maxima (hl : Infinite L)
    (hT : ∀ D : Set L, ℵ₀≤#D →
      #{a : I×ℤ | InfHits (shiftEntry t) a D} ≤ spectrumF (#D))
    (hJ : ∀ θ : Cardinal, ℵ₀<θ → θ<𝔠 → θ.ord.cof=ℵ₀ →
      ∃ J : Set L, #J≤θ ∧ Order.succ θ≤#{i : I | ∀ n : ℕ, t i (n:ℤ)∈J})
    (θ : Cardinal) (hθ : ℵ₀≤θ) (hc : θ≤𝔠) :
    ∃ D : Set (O.A eS eT), #D=θ ∧
      #(AllHits (O.R eS eT) D)=spectrumF θ ∧ #(InfiniteHits (O.R eS eT) D)=spectrumF θ := by
  have low : ∃ D : Set (O.A eS eT), #D=θ ∧ spectrumF θ≤#(AllHits (O.R eS eT) D) := by
    by_cases h : ℵ₀<θ ∧ θ.ord.cof=ℵ₀
    · by_cases he : θ=𝔠
      · subst θ
        rw [spectrumF_continuum]
        exact O.profile_lower_self eS eT hθ hc
      · obtain ⟨J,hJ',hrows⟩ := hJ θ h.1 (lt_of_le_of_ne hc he) h.2
        rw [spectrumF,ite_eq_left h]
        exact O.profile_lower_jump eS eT hθ hc J hJ' hrows
    · rw [spectrumF,ite_eq_right h]
      exact O.profile_lower_self eS eT hθ hc
  obtain ⟨D,hD,hlow⟩ := low
  have hupper := O.profile_upper eS eT hl hT D (hD.symm ▸ hθ)
  rw [hD] at hupper
  have hPQ := Cardinal.mk_le_mk_of_subset (allHits_subset_infiniteHits (O.R eS eT) D)
  exact ⟨D,hD,le_antisymm (hPQ.trans hupper) hlow,le_antisymm hupper (hlow.trans hPQ)⟩

end OuterData
end PullbackSpectrumMAD
