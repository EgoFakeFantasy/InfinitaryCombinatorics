import Mathlib.Data.Set.Card
import InfinitaryCombinatorics.PCF.Sh805.CutFibres
import InfinitaryCombinatorics.PCF.Sh805.FinitePanels

/-!
# Finite-colour tests at the second cut

These statements make no assumption that a prescribed outer law
already disintegrates over the actual fibres.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section CountableSiteRows

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)}

theorem site_sequence (hj : Order.cof (Iio j) = ℵ₀) :
    ∃ c : ℕ → Point δ, (∀ n, c n < j) ∧ ∀ y < j, ∃ n, y ≤ c n := by
  obtain ⟨A,hA,hc⟩ := Order.exists_cof_eq (Iio j)
  have ha : #A = ℵ₀ := hc.trans hj
  let _ := mk_ne_zero_iff.mp (ha.trans_ne aleph0_pos.ne')
  let _ := mk_le_aleph0_iff.mp ha.le
  obtain ⟨f,hf⟩ := exists_surjective_nat A
  refine ⟨fun n => (f n).val.val,fun n => (f n).val.property,?_⟩
  intro y hy
  obtain ⟨t,ht,hyt⟩ := hA ⟨y,hy⟩
  obtain ⟨n,hn⟩ := hf ⟨t,ht⟩
  exact ⟨n,by change y ≤ (f n).val.val; rw [hn]; exact hyt⟩

end CountableSiteRows

section RowColorRanks

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

def rowColors (c : Point δ → L) (S : Set (Point δ)) : Set L :=
  {t | PcfProject.Stationary {i ∈ S | c i = t}}

theorem rowColors.mono (hs : S ⊆ T) : rowColors c S ⊆ rowColors c T :=
  fun t hx => stationary_mono (S := {j ∈ S | c j = t}) (fun _ hi => ⟨hs hi.1,hi.2⟩) hx

theorem rowColors.mod_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (h : ¬ PcfProject.Stationary (S \ T)) : rowColors c S ⊆ rowColors c T := by
  intro l hl
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  refine stationary_mono ?_ (stationary_diff_of_nonstationary hco hl h)
  intro i hi
  exact ⟨Classical.byContradiction fun h' => hi.2 ⟨hi.1.1,h'⟩,hi.1.2⟩

theorem rowColors.exists_minimum [Fintype L] (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) (c : Point δ → L) (R : Set (Point δ) → Set (Point δ)) :
    ∃ S : Set (Point δ), PcfProject.Stationary S ∧
      ∀ T, PcfProject.Stationary T → ¬ rowColors c (R T) ⊂ rowColors c (R S) := by
  classical
  let _ := point_nonempty hd
  let p (n : ℕ) := ∃ S : Set (Point δ), PcfProject.Stationary S ∧ (rowColors c (R S)).ncard = n
  have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have hex : ∃ n, p n := ⟨_,univ,univ_stationary hco,rfl⟩
  obtain ⟨S,hS,hc⟩ := Nat.find_spec hex
  refine ⟨S,hS,fun T ht h => ?_⟩
  exact (Nat.find_min' hex ⟨T,ht,rfl⟩).not_gt
    ((Set.ncard_lt_ncard h (Set.toFinite _)).trans_eq hc)

end RowColorRanks

section CutColorFailure

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

theorem CutColorEdge.escape [Fintype L] (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hD : IsClub D) (c : Point δ → L)
    (hc : ¬∃ x : CutFiber P, x.site ∈ D ∧ x.law.Eventually (fun j => j ∈ D ∧ c j = c x.site))
    (hs : PcfProject.Stationary (clubSites P E))
    (he : ∀ T, PcfProject.Stationary T → ¬rowColors c (clubSites P T) ⊂ rowColors c (clubSites P E)) :
    ∃ T ⊆ clubSites P E, PcfProject.Stationary T ∧
      ∀ S ⊆ T, PcfProject.Stationary S →
        PcfProject.Stationary (clubSites P S \ clubSites P E) := by
  let _ := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hl : #L < Order.cof (Point δ) :=
    (mk_lt_aleph0_iff.mpr inferInstance).trans (hu.trans_eq hco.symm)
  obtain ⟨l,T,hT,ht,hcT⟩ := exists_stationary_eqOn_const_of_small_codomain hcf
    (Cardinal.lift_lt.mpr hl) c (stationary_inter_isClub hcf hs hD)
  have hm : l ∈ rowColors c (clubSites P E) :=
    stationary_mono (S := T) (fun _ hi => ⟨(hT hi).1,hcT hi⟩) ht
  refine ⟨T,(show T ⊆ clubSites P E ∩ D from hT).trans inter_subset_left,ht,?_⟩
  intro S hS hst
  by_contra hn
  apply he S hst
  refine ⟨rowColors.mod_club hd hu hn,fun hk => ?_⟩
  obtain ⟨i,⟨⟨U,hU,hU'⟩,hi⟩,hi'⟩ := hk hm D hD
  exact hc ⟨⟨(i,U),hU⟩,hi',U.eventually_mono hU' (fun j hj =>
    ⟨(hT (hS hj)).2,(show c j = l from hcT (hS hj)).trans hi.symm⟩)⟩

end CutColorFailure

section SecondCutDifference

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}

def HasSecondCutDifference (k : Point δ → Cardinal.{u}) (E T : Set (Point δ)) : Prop :=
  ∀ S ⊆ T, PcfProject.Stationary S → PcfProject.Stationary (lateFront k S \ lateFront k E)

theorem FiniteRowClub.second_difference (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ)
    (hn : ¬ CutSelfReturn (allLateCuts k) hd hu) :
    ∃ C E G d T, CutRowData k μ G C ∧ TracePlateau k μ G E d ∧
      T ⊆ lateFront k E ∧ PcfProject.Stationary T ∧ HasSecondCutDifference k E T := by
  classical
  have hn' := mt (cutSelfReturn_iff (allLateCuts.ultra (k := k)) hd hu).mpr hn
  unfold CutColorEdge at hn'
  obtain ⟨L,hl⟩ := not_forall.mp hn'
  obtain ⟨hL,hcol'⟩ := not_forall.mp hl
  let _ : Fintype L := hL
  obtain ⟨c,hc'⟩ := not_forall.mp hcol'
  obtain ⟨D,hD⟩ := not_forall.mp hc'
  obtain ⟨hD,hcol⟩ := Classical.not_imp.mp hD
  obtain ⟨S,hs,hmin⟩ := rowColors.exists_minimum hd hu c (lateFront k)
  obtain ⟨C,E,G,d,a,hE,h,q,_,_,w,_⟩ := hf.panel_reservoir hm hd hu hk hb hg hc he hw hbad hs
  have hmin' (T : Set (Point δ)) (ht : PcfProject.Stationary T) :
      ¬ rowColors c (lateFront k T) ⊂ rowColors c (lateFront k E) := by
    intro h'
    exact hmin T ht (⟨h'.1.trans (rowColors.mono (lateFront.mono hE)),fun hsub => h'.2 ((rowColors.mono (lateFront.mono hE)).trans hsub)⟩)
  obtain ⟨T,hT,hst,ht⟩ := CutColorEdge.escape hd hu hD c hcol w.late hmin'
  exact ⟨C,E,G,d,T,h,q,hT,hst,ht⟩

end SecondCutDifference

end InfinitaryCombinatorics.PCF
