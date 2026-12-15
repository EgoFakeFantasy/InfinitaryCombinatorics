import InfinitaryCombinatorics.PCF.StationarySuccessorTransfer

/-!
# Finite generator covers on a club

The ordinary-spectrum consequence of the normal calculation for
Sh:805, Theorem 2.8. For any stationary set find an ordinary spectrum
member in the finite interval by first restricting a normal ideal.
Its least ultrafilter cofinality is represented by a normal ideal on
the same set. In particular the ultrafilter need not be normal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ δ τ : Cardinal.{u}} {n : ℕ}

/-- Least cofinality seen above an arbitrary proper ideal. One
localization suffices to witness it as a true cofinality. -/
theorem least_cofinality_extension (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hj : J.IsProper) :
    ∃ τ, τ.IsRegular ∧ (belowIdeal a τ).Le J ∧
      (∃ U : Ideal I, U.IsUltrafilterDual ∧ J.Le U ∧
        HasTrueCofinality (frame a U) (length τ)) ∧
      ∃ B : Set I, Generates a τ B ∧ (J.localize (· ∈ B)).IsProper ∧
        HasTrueCofinality (frame a (J.localize (· ∈ B))) (length τ) := by
  let T : Set Cardinal.{u} := {ν | ν.IsRegular ∧ ∃ U : Ideal I, U.IsUltrafilterDual ∧
    J.Le U ∧ HasTrueCofinality (frame a U) (length ν)}
  have hne : T.Nonempty := by
    obtain ⟨U,hu,hj'⟩ := exists_ultrafilterDual_ideal_extending _ hj
    obtain ⟨ν,hν,h⟩ := ultra_tcf_indexed hr hu
    exact ⟨ν,hν,U,hu,hj',h⟩
  obtain ⟨ν,⟨hν,U,hu,hju,ht⟩,hmin⟩ := Cardinal.lt_wf.has_min T hne
  have hle : (belowIdeal a ν).Le J := by
    intro X hx
    by_contra hn
    obtain ⟨V,hv,hjv,he⟩ := (SetIdeal.positive_iff_ultra J {i | X i}).mp hn
    obtain ⟨ρ,hρ,h⟩ := ultra_tcf_indexed hr hv
    exact hmin ρ ⟨hρ,V,hv,hjv,h⟩ ((cofBelow_iff a h ν).mp
      (hx V hv fun hs => (hv.small_iff_not_eventually X).mp hs he))
  obtain ⟨B,hB⟩ := progressive_generator hr hp (show Possible a ν from ⟨hν,U,hu,ht⟩)
  have hK := (J.localize_isProper_iff (· ∈ B)).mpr
    (fun hs => ultra_generator hr hp hB hu ht (hju B.Mem hs))
  have he : (J.localize (· ∈ B)).Eventually (· ∈ B) := J.subset_small J.empty_small fun _ h => h.1 h.2
  exact ⟨ν,hν,hle,⟨U,hu,hju,ht⟩,B,hB,hK,
    (hB.tcf_of_eventually hr hp hK (Ideal.le_trans hle (J.le_localize _)) he).2⟩

variable {d k : Point δ → Cardinal.{u}} {S : Set (Point δ)}

/-- Every stationary restriction detects some ordinary possible
cofinality in the finite successor window. The height hypothesis
need hold only on a club. -/
theorem stationary_finStep_hit (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (d i).IsRegular) (hp : ∀ i, δ < d i) (hb : ∀ i, d i < μ)
    (he : ∀ ρ < μ, (pointNS hd hu).Eventually fun i => ρ < d i)
    (hw : (pointNS hd hu).Eventually fun i => d i ≤ finStep (k i) n)
    (hs : PcfProject.Stationary S) :
    ∃ j : Fin n, OnSupport d S (finStep μ (j.val+1)) := by
  let K := (pointNS hd hu).localize S.Mem
  have hj : K.IsProper := (Ideal.localize_isProper_iff _ _).mpr
    (fun h => (nonstationary_iff_not_stationary S).mp h hs)
  have hp' (i) : #(Point δ) < d i := (mk_ord_toType _).trans_lt (hp i)
  obtain ⟨ν,hν,_,⟨U,hU,hku,h⟩,B,hB,hB',ht⟩ := least_cofinality_extension hr hp' hj
  have hle : (pointNS hd hu).Le (K.localize (· ∈ B)) :=
    Ideal.le_trans (Ideal.le_localize _ _) (K.le_localize (· ∈ B))
  have hn := ((pointNS_normal hd hu).localize S).localize B
  have hbound := hn.tcf_le_finStep hd hu hl hm hk hc hr hb hB' (fun ρ hρ => hle _ (he ρ hρ))
    (hle _ hw) hν ht
  have hhigh : μ < ν := by
    by_contra! hno
    have hlo := below_le_of_tails hm hr he
    have hsmall := below_mono d (Order.succ_le_succ hno) B.Mem hB.small
    exact hB' ((pointNS hd hu).subset_small (hlo _ hsmall) fun i h' => h'.1.2)
  obtain ⟨j,rfl⟩ := mem_finStep_interval hhigh hbound
  have heS : K.Eventually (· ∈ S) := (pointNS hd hu).subset_small
    (pointNS hd hu).empty_small fun _ h' => h'.1 h'.2
  exact ⟨j,U,hU,(fun h' => (hU.small_iff_not_eventually S.Mem).mp h' (hku _ heS)),h⟩

/-- One club lies inside a prescribed collection of generators
covering the finite window. We allow a map into a larger ambient
product and generators chosen there rather than on the row. -/
theorem finStep_club_cover (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hl : δ < μ)
    (hm : μ.IsSingular) (hk : ∀ i, k i < μ) (hc : ContinuousBelow k)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (f : Point δ → I) (hi : ∀ i, δ < a (f i)) (hb : ∀ i, a (f i) < μ)
    (he : ∀ ρ < μ, (pointNS hd hu).Eventually fun i => ρ < a (f i))
    (hw : (pointNS hd hu).Eventually fun i => a (f i) ≤ finStep (k i) n)
    {W : Set I} (hW : ∀ j : Fin n, ∃ B, Generates a (finStep μ (j.val+1)) B ∧ B ⊆ W) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, f i ∈ W := by
  let T := {i | f i ∉ W}
  suffices ¬ PcfProject.Stationary T by
    obtain ⟨C,hC,h⟩ := (not_stationary_iff_exists_club_avoids T).mp this
    exact ⟨C,hC,fun i hi => Classical.byContradiction (h i hi)⟩
  intro ht
  obtain ⟨j,hj⟩ := stationary_finStep_hit (d := a ∘ f) hd hu hl hm hk hc
    (fun i => hr _) hi hb he hw ht
  have hx := (onSupport_image_local f hr T
    (fun i _ => (mk_set_le _).trans_lt ((mk_ord_toType _).trans_lt (hi i)))).mpr hj
  obtain ⟨B,hB,hsub⟩ := hW j
  apply (support_test hr hp hB).mp hx
  apply Ideal.subset_small _ (Ideal.empty_small _)
  rintro _ ⟨⟨i,hi,rfl⟩,hb'⟩
  exact hi (hsub hb')

end InfinitaryCombinatorics.PCF
