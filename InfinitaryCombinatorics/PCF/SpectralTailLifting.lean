import InfinitaryCombinatorics.PCF.SpectralRankSystem
import InfinitaryCombinatorics.PCF.FirstSupportCut

/-!
# Lifting a partial transfer family across a constant fibre

The labels which disappear on the upper subproduct receive only
their original rows on the bottom fibre.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- A transfer family on the strict tail suffices for any prescribed
list, provided the remaining fibre is the least possible factor. -/
theorem lift_spectral_tail (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) {S : Set I}
    (fib : ∀ i ∉ S, a i = Order.succ #I)
    (tail : let c (i : S) := a i.val
            let Y := {x | Possible c (b x)}
            ∃ B : Y → Set S, (∀ y, Generates c (b y.val) (B y)) ∧
              SpectralTransfer c (fun y => b y.val) B) :
    ∃ G : X → Set I, (∀ x, Generates a (b x) (G x)) ∧ SpectralTransfer a b G := by
  classical
  let c (i : S) := a i.val
  let Y := {x | Possible c (b x)}
  have reg (i : S) : (c i).IsRegular := hr _
  have hi (i : S) := (mk_set_le S).trans_lt (hp i)
  obtain ⟨B,gB,tB⟩ := tail
  choose A gA using fun x => progressive_generator hr hp (hb x)
  let F (x : X) := {i | ∃ y : Y, y.val = x ∧ i ∈ Subtype.val '' B y}
  let G (x : X) := (A x \ S) ∪ F x
  refine ⟨G,fun x => ?_,SpectralExpansionBound.transfer ?_ hr hp hb⟩
  · have low := (belowIdeal a _).subset_small (gA x).small (diff_subset (t := S))
    have up : (belowIdeal a (Order.succ (b x))).Small (· ∈ (F x)) := by
      by_cases h : x ∈ Y
      · let z : Y := ⟨x,h⟩
        apply (belowIdeal a _).subset_small
          ((below_image_iff Subtype.val hr hi _).mpr (gB z).small)
        rintro i ⟨y,e,h'⟩
        exact (show y = z from Subtype.ext e) ▸ h'
      apply (belowIdeal a _).subset_small (belowIdeal a _).empty_small
      rintro i ⟨y,rfl,_⟩
      exact (h y.property).elim
    apply generator_of_ultra hr hp ((belowIdeal a _).union_small low up)
    intro U hu ht bad
    have inside : ¬ U.Small (· ∈ S) := by
      intro s
      apply ultra_generator hr hp (gA x) hu ht
      exact U.subset_small (U.union_small s bad) fun i p =>
        or_iff_not_imp_left.mpr fun q => Or.inl ⟨p,q⟩
    let z : Y := ⟨x,(possible_restrict_iff hr S).mpr ⟨U,hu,inside,ht⟩⟩
    apply (gB z).not_on_compl reg hi
    apply (onSupport_image_local Subtype.val hr _ (fun i _ => (mk_set_le _).trans_lt
      (hi i))).mp
    refine ⟨U,hu,fun miss => inside (U.subset_small (U.union_small bad miss) ?_),ht⟩
    intro i p
    exact or_iff_not_imp_left.mpr fun q => ⟨⟨i,p⟩,fun h => q
      (Or.inr ⟨z,rfl,⟨i,p⟩,h,rfl⟩),rfl⟩
  intro ν hv
  obtain ⟨T,hT⟩ := progressive_generator hr hp hv
  obtain ⟨i,li⟩ := hv.lower hr
  have low : (belowIdeal a (Order.succ ν)).Small (· ∈ Sᶜ) := by
    apply (below_iff_onSupport (S := Sᶜ) hr).mpr
    intro θ h
    obtain ⟨j,p,_⟩ := h.lower hr
    obtain ⟨U,hu,hc⟩ := ((possible_restrict_iff hr _).mpr h).2
    change HasTrueCofinality (frame (fun i : (Sᶜ : Set I) => a i.val) U) (length θ) at hc
    rw [show (fun i : (Sᶜ : Set I) => a i.val) = fun _ => a j from
      funext fun k => (fib k k.property).trans (fib j p).symm] at hc
    have e := unique_tcf _ hc (constant_tcf (hr j) ((mk_set_le _).trans_lt (hp j)) hu.1)
    exact Order.lt_succ_iff.mpr ((e.trans (fib j p)).trans_le (
      (Order.succ_le_of_lt (hp i)).trans li))
  have up := (below_image_iff Subtype.val hr hi _).mpr (tB.cross_small reg hr (fun i => (mk_set_le S).trans_lt (hp i)) hT.small)
  refine ⟨_,hT,(belowIdeal a _).subset_small ((belowIdeal a _).union_small low up) ?_⟩
  rintro i ⟨x,hx,lo|⟨y,rfl,j,hj,rfl⟩⟩
  · exact Or.inl lo.2
  exact Or.inr ⟨j,⟨y,hx,hj⟩,rfl⟩

end InfinitaryCombinatorics.PCF
