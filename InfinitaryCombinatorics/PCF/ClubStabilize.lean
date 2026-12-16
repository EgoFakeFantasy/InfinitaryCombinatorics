import InfinitaryCombinatorics.PCF.ClubPeakMap

/-!
# A peak score stable on stationary sets under every subsequent club thinning
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

variable {f : Set (Point δ) → Point δ → Cardinal.{u}}

theorem cut_countable_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    {A : ℕ → Set (Point δ)} (ha : ∀ n, IsClub (A n)) : IsClub (⋂ n, A n) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  exact IsClub.iInter (hco.trans_ne hu.ne') hω ha

theorem ClubPeakMap.stable (w : ClubPeakMap P b f) (v : ClubPressure E P)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) :
    ∃ D, IsClub D ∧ ∀ T, IsClub T → PcfProject.Stationary
      {i ∈ clubSites P (D ∩ T) | f (D ∩ T) i = f D i} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  by_contra hn
  let A := {D : Set (Point δ) // IsClub D}
  have lower (D : A) : ∃ T : A, T.val ⊆ D.val ∧
      ∀ i ∈ T.val, i ∈ clubSites P T.val → f T.val i < f D.val i := by
    have bad := fun h' => hn ⟨D.val,D.property,h'⟩
    obtain ⟨T,hT⟩ := not_forall.mp bad
    obtain ⟨ht,hns⟩ := Classical.not_imp.mp hT
    obtain ⟨X,hX,hno⟩ := (not_stationary_iff_exists_club_avoids _).mp hns
    refine ⟨⟨D.val ∩ T ∩ X,(D.property.inter hco ht).inter hco hX⟩,
      fun _ hx => hx.1.1,fun i hi hm => ?_⟩
    have hh : i ∈ clubSites P (D.val ∩ T) := by
      obtain ⟨U,hU⟩ := hm
      exact ⟨U,clubWindow_mono inter_subset_left hU⟩
    exact (w.mono inter_subset_left hm).trans_lt ((w.mono inter_subset_left hh).lt_of_ne
      (fun he => hno i hi.2 ⟨hh,he⟩))
  choose g _hs hg using lower
  let A₀ : A := ⟨univ,IsClub.univ⟩
  let a (n : ℕ) := (g^[n]) A₀
  let D (n : ℕ) := (a n).val
  have hd' := cut_countable_club hd hu (A := D) fun n => (a n).property
  obtain ⟨i,⟨U,hU⟩,hi⟩ := v.many _ hd' _ hd'
  have aux (n : ℕ) : f (D (n+1)) i < f (D n) i := by
    have he : D (n+1) = (g (a n)).val := by simp only [D,a,Function.iterate_succ_apply']
    have hm : i ∈ clubSites P (D (n+1)) :=
      ⟨U,clubWindow_mono (iInter_subset D (n+1)) hU⟩
    have h' := mem_iInter.mp hi (n+1)
    rw [he] at hm h' ⊢
    exact hg (a n) i h' hm
  obtain ⟨_,⟨n,rfl⟩,hmin⟩ := wellFounded_lt.has_min
    (range fun n => f (D n) i) ⟨_,0,rfl⟩
  exact hmin _ ⟨n+1,rfl⟩ (aux n)

end InfinitaryCombinatorics.PCF
