import Formalizations.CHBracket.RelativeRank

/-!
# The parameter form and the countable closure form in pure set theory

The quantifier over parameters ranges over all of H(κ⁺) as computed in
the ambient structure. The same source contains the rank segment and
the parameter. The measure lies in the ambient structure.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate OmegaClosed_d / omegaClosed_m (U w) in S :=
  ⟪∀ R, sequence_sat_l(w,R) → into_sat_l(w,R,U) → R ∈ U⟫

set_predicate CountableSource_d / countableSource_m (U k w) in S :=
  ⟪model_sat_l(U) ∧ orders_sat_l(U) ∧ sameSize_sat_l(U,k) ∧ k ∈ U ∧
    omegaClosed_sat_l(U,w)⟫

set_predicate Rich_d / rich_m (k) in S using I :=
  ⟪start_sat_l(k) ∧ inaccessible_sat_l(k) ∧ ∃ V, v_sat_l(k,V) ∧
    ∀ x, light_sat_l(k,x) → ∃ U D,
      source_sat_l(U,k) ∧ V ∈ U ∧ x ∈ U ∧ measure_sat_l(k,U,D)⟫

set_predicate CountableSupply_d / countableSupply_m (k) in S using I :=
  ⟪start_sat_l(k) ∧ ∃ w V, Formula.satisfies_isOmega_iff(w) ∧ v_sat_l(k,V) ∧
    ∀ x, light_sat_l(k,x) → ∃ U D,
      countableSource_sat_l(U,k,w) ∧ V ∈ U ∧ x ∈ U ∧ measure_sat_l(k,U,D)⟫

set_predicate Reduction_d / reduction_m () bound in S using I :=
  ⟪∀ k, (strongAt_sat_l(k) ↔ rich_sat_l(k)) ∧
    (rich_sat_l(k) → countableSupply_sat_l(k))⟫

set_predicate HasSupply_d / hasSupply_m () bound in S using I :=
  ⟪∃ k, countableSupply_sat_l(k)⟫

end

def reduction : Sentence := ⟨reduction_m,reduction_m_freeClosed⟩
def hasSupply : Sentence := ⟨hasSupply_m,hasSupply_m_freeClosed⟩

section
variable (z : S.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
include z

theorem subset_light (h : Start_d S κ) {A} (a : S.MemberSubset A κ) : Light_d J κ A := by
  have Z := ZFC.models_zf_l z
  obtain ⟨T,t⟩ := KP.exists_insert (ZF.modelsKP Z) κ A
  obtain ⟨_,w⟩ := ZF.exists_omega Z
  have c := ZF.exists_inclusionInjection Z J (show S.MemberSubset κ κ from fun _ m => m)
  refine ⟨T,?_,(t _).mpr (.inr rfl),ZF.infinite_insert_l J Z w (infinite Z h w) c t⟩
  intro x m y n
  exact (t _).mpr (.inl (((t x).mp m).elim (fun p => h.1.1 x p y n) (fun e => a _ (e ▸ n))))

theorem rich (h : StrongAt_d S κ) : Rich_d J κ := by
  have Z := ZFC.models_zf_l z
  obtain ⟨V,b⟩ := ZF.v_exists_l J Z (ordinal (ZF.modelsKP Z) h.1.1)
  refine ⟨h.1,inaccessible z h,V,b,fun x p => ?_⟩
  obtain ⟨Y,r,W,d,m⟩ := with_rank z h p
  exact ⟨W.U,W.D,W.src,ZF.v_unique_l J Z r b ▸ d,m,W.meas⟩

theorem rich_iff : StrongAt_d S κ ↔ Rich_d J κ := by
  refine ⟨rich z,?_⟩
  rintro ⟨h,_,_,_,f⟩
  refine ⟨h,fun A a => ?_⟩
  obtain ⟨U,D,t,_,m,n⟩ := f _ (subset_light z h a)
  exact ⟨U,D,t,m,n⟩

theorem weaken (h : Rich_d J κ) : CountableSupply_d J κ := by
  obtain ⟨b,⟨⟨w,u,v⟩,_,_⟩,V,t,f⟩ := h
  refine ⟨b,w,V,u,t,fun x m => ?_⟩
  obtain ⟨U,D,⟨a,c,d,e,l⟩,r,p,q⟩ := f _ m
  exact ⟨U,D,⟨a,c,d,e,l _ v⟩,r,p,q⟩

end

theorem derive_reduction : Derives ZFC reduction := by
  apply Object.LargeModels.complete (.zf .extensionality)
  intro M z
  let I := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  rw [Object.at_env _ M.nonempty.some]
  exact (reduction_sat_l I z.1 _).mpr fun _ => ⟨rich_iff z,weaken z⟩

end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
