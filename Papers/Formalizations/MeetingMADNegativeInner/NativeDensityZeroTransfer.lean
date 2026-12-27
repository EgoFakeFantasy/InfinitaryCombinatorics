import Formalizations.MeetingMADNegativeInner.NativeDensityZeroSentence
import Formalizations.MeetingMADNegativeGlobal.NativeDensityArithmetic
import Formalizations.MeetingMADNegativeInner.NativeFinalRelativeConsistency

/-! The actual dyadic summable ideal is carried into the ordinary
density-zero ideal under the canonical physical flattening. The argument
uses cumulative tail estimates, the preceding complete row for the
physical denominator, a two-bit comparison, and finite head absorption. -/
namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w K W F X Y : M.Domain}

/-- A restricted inverse of the actual flattening gives an injection
whenever each selected physical point has its preimage in T. -/
theorem grid_inverse_le_of_entries {S T : M.Domain}
    (bij : M.IsSetBijectionFromTo pairs F W w)
    (avail : ∀ x, M.mem x S → ∃ p, M.mem p T ∧ Entry_d M p x F) :
    M.CardinalLessOrEqual pairs S T := by
  obtainₛ G,fn,law := ⟪x ∈ S ↦ p ∈ T | entry_sat_l(p,x,F)⟫ using pairs
  case unique => intro x _ p q px qx; exact bij.1.2 p q x px qx
  case bound =>
    intro x p hx px
    obtain ⟨q,qT,qx⟩ := avail x hx
    exact bij.1.2 p q x px qx ▸ qT
  exact ⟨G,fn,fun x y p xp yp => bij.1.1.1.2 p x y ((law x p).mp xp).2 ((law y p).mp yp).2⟩

/-- Every small subset of the dyadic summable grid has physical
asymptotic density zero. All comparisons concern literal finite cardinal
products, so this also holds in arbitrary nonstandard ZFC models. -/
theorem dyadic_grid_image_density_zero (hw : M.IsOmega w) (grid : DyadicGrid_d pairs w K W)
    (bij : M.IsSetBijectionFromTo pairs F W w) (order : GridOrderLaw F)
    (small : DyadicSmall_d pairs w K W X) (im : GridImage_d M F X Y) :
    DensityZeroSmall_d pairs w Y := by
  let ow := hw.isOrdinal kp
  have subY : M.MemberSubset Y w := fun y hy => by
    obtain ⟨p,_,py⟩ := (im y).mp hy
    exact bij.1.1.output_mem_of_pairMember py
  refine ⟨subY,fun m hm => ?_⟩
  obtain_dep ⟨Q,pQ⟩ := ZF.exists_powerSet zf ((1+1 : Mesh Z hw).val)
  have fQ := ZF.finite_power_l zf pairs hw (1+1 : Mesh Z hw).small pQ
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  have Qne : ∃ x, M.mem x Q := ⟨o,(pQ o).mpr (fun x hx => (empty x hx).elim)⟩
  obtain ⟨ms,msw,absorb⟩ := scaled_prefix_absorb_exists Z hw hm fQ Qne
  obtain ⟨a,aw,tail⟩ := (dyadic_small_prefix_tail_null Z hw grid small) ms msw
  obtain ⟨H,hH⟩ := grid_prefix_exists Z W a
  obtain ⟨b₀,b₀w,abs⟩ := absorb H (grid_prefix_finite Z hw aw grid hH)
  obtain ⟨b₁,b₁w,threshold⟩ := grid_flat_row_threshold Z hw aw grid bij order
  obtain ⟨b,bw,b0b,b1b⟩ : ∃ b, M.mem b w ∧ M.MemberSubset b₀ b ∧ (b₁ = b ∨ M.mem b₁ b) := by
    rcases ow.compare_eq_l Z.1 b₀w b₁w with eq | lt | gt
    · exact ⟨b₁,b₁w,eq ▸ fun _ h => h,.inl rfl⟩
    · exact ⟨b₁,b₁w,(ow.mem b₁w).transitive.memberSubset lt,.inl rfl⟩
    · exact ⟨b₀,b₀w,fun _ h => h,.inr gt⟩
  refine ⟨b,bw,fun k kw bk => ?_⟩
  have b₀k : M.MemberSubset b₀ k := fun x hx => (ow.mem kw).transitive b bk x (b0b x hx)
  have b₁k : M.mem b₁ k := b1b.elim (fun eq => eq.symm ▸ bk)
    (fun lt => (ow.mem kw).transitive b bk b₁ lt)
  obtain ⟨p,pW,pk⟩ := bij.2 k kw
  obtain ⟨n,c,nw,cw,pc⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 p pW
  have an := threshold k p n c b₁k pc pk
  obtain ⟨t,tw,tn⟩ := hw.exists_predecessor_of_mem_of_nonempty zf nw ⟨a,an⟩
  obtain ⟨l,nl,lw⟩ := hw.1.2 n nw
  have al : M.MemberSubset a l := fun x hx => (ow.mem lw).transitive n nl.predecessor_mem x
    ((ow.mem nw).transitive a an x hx)
  obtain ⟨J,L,TJ,hJ,pL,prodTJ,leJL⟩ := tail l lw al
  obtain_dep ⟨P,pP⟩ := ZF.exists_powerSet zf t
  obtain_dep ⟨D,prodD⟩ := ZF.exists_cartesianProduct zf pairs P Q
  have leLD := two_step_power_bound Z hw tn nl tw nw pP pL pQ prodD
  have lePk := grid_flat_previous_row_bound Z hw grid bij order pc pk tn.predecessor_mem pP
  obtain_dep ⟨V,prodV⟩ := ZF.exists_cartesianProduct zf pairs k Q
  have leDV := CantorMass.product Z prodD prodV lePk (CantorMass.refl Z Q)
  obtain ⟨R,hR⟩ := density_section_exists Z Y k
  obtainₛ R₀,hR₀ := ⟪y ∈ R | ∃ q ∈ X, entry_sat_l(q,y,F) ∧ prefixToken_sat_l(a,q)⟫
  obtainₛ R₁,hR₁ := ⟪y ∈ R | y ∉ R₀⟫
  have finR : Finite_d pairs w R := ⟨k,kw,CantorMass.inc Z (fun y hy => ((hR y).mp hy).2)⟩
  have fin0 : Finite_d pairs w R₀ := ⟨k,kw,CantorMass.inc Z
    (fun y hy => ((hR y).mp ((hR₀ y).mp hy).1).2)⟩
  have fin1 : Finite_d pairs w R₁ := ⟨k,kw,CantorMass.inc Z
    (fun y hy => ((hR y).mp ((hR₁ y).mp hy).1).2)⟩
  have un : M.IsUnionOfTwo R R₀ R₁ := by
    intro y
    exact ⟨fun hy => Classical.em (M.mem y R₀) |>.elim Or.inl (fun hn => .inr ((hR₁ y).mpr ⟨hy,hn⟩)),
      fun hy => hy.elim (fun h => ((hR₀ y).mp h).1) (fun h => ((hR₁ y).mp h).1)⟩
  have dis : M.IsDisjoint R₀ R₁ := by
    intro y both
    exact ((hR₁ y).mp both.2).2 both.1
  have le0 : M.CardinalLessOrEqual pairs R₀ H := by
    apply grid_inverse_le_of_entries Z bij
    intro y hy
    obtain ⟨_,q,qx,qy,i,ia,z,qz⟩ := (hR₀ y).mp hy
    exact ⟨q,(hH q).mpr ⟨small.1 q qx,i,ia,z,qz⟩,qy⟩
  have le1 : M.CardinalLessOrEqual pairs R₁ J := by
    apply grid_inverse_le_of_entries Z bij
    intro y hy
    obtain ⟨hyR,no0⟩ := (hR₁ y).mp hy
    obtain ⟨hyY,yk⟩ := (hR y).mp hyR
    obtain ⟨q,qX,qy⟩ := (im y).mp hyY
    obtain ⟨i,z,iw,zw,qz⟩ := dyadic_grid_point_bound Z w hw grid.1 grid.2.2 q (small.1 q qX)
    have il : M.mem i l := by
      rcases (order q p i z n c y k qz pc qy pk).mp yk with lt | ⟨eq,_⟩
      · exact (nl i).mpr (.inl lt)
      · exact eq.symm ▸ nl.predecessor_mem
    exact ⟨q,(hJ q).mpr ⟨qX,⟨i,il,z,qz⟩,fun h => no0 ((hR₀ y).mpr ⟨hyR,q,qX,qy,h⟩)⟩,qy⟩
  obtain_dep ⟨U,prodU⟩ := ZF.exists_cartesianProduct zf pairs ms R₁
  have leUJ := CantorMass.product Z prodU prodTJ (CantorMass.refl Z ms) le1
  have leUV := CantorMass.trans Z leUJ (CantorMass.trans Z leJL (CantorMass.trans Z leLD leDV))
  obtain_dep ⟨T,prodT⟩ := ZF.exists_cartesianProduct zf pairs m R
  exact ⟨R,T,hR,prodT,abs k kw b₀k R₀ R₁ R U V T fin0 fin1 finR dis un le0 prodU prodV leUV prodT⟩

include Z in
theorem fixed_dyadic_implies_no_z_mad (h : M.SatisfiesSentence fixedDyadicAllMadSentence) :
    M.SatisfiesSentence noZMadSentence := by
  obtain ⟨w,K,W,hw,grid,all⟩ := (fixed_dyadic_sentence_iff Z).mp h
  obtain ⟨F,bij,order⟩ := grid_flatten Z hw grid
  apply (no_z_mad_sentence_iff Z).mpr
  refine ⟨w,hw,fun A hA => ?_⟩
  obtain ⟨f,red⟩ := all A hA
  exact density_zero_reduction_of_grid Z bij red
    (fun X Y small im => dyadic_grid_image_density_zero Z hw grid bij order small im)

/-- Bare Con(ZFC) consistency of the actual literal density-zero
negative MAD assertion, jointly with no inner measurable. -/
theorem no_z_mad_no_inner_measurable_consistency (hcon : Consistent ZFC) :
    Consistent (fun s => ZFC s ∨ s=noZMadSentence ∨ s=noTransitiveZfcInLSentence) := by
  obtain ⟨N,C,hfixed,_,hno,_⟩ := exists_negative_mad_no_inner_measurable_model_of_consistency hcon
  exact joint_consistency_of_model C noZMadSentence (fixed_dyadic_implies_no_z_mad C hfixed) hno

#print axioms dyadic_grid_image_density_zero
#print axioms fixed_dyadic_implies_no_z_mad
#print axioms no_z_mad_no_inner_measurable_consistency
end Formalizations.MeetingMADNegativeInner
