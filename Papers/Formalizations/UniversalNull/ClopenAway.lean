import Formalizations.UniversalNull.FilterRealization
import Formalizations.UniversalNull.CarriesAt

/-! A clopen cover lifts to a Boolean inequality. A positive value in some generic extension therefore selects one of the two pieces, possibly below a stronger condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples Samples.Pricing Samples.Disintegration Birth BooleanZF
variable {Γ Ψ Φ : M.Domain}
open RandomInput Prefix Support Compression
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)

include hw py onto stage part in
theoremₛ clopen_away (us : ent U s Ψ) (ax : ent X x Ψ) (yy : ent Y y Ψ)
    (cov : ∀ i, M.mem i U → ¬ M.mem i X → M.mem i Y)
    (neg : Imp_d pairs D V x z n) (cut : Meet_d pairs D V s n d) :
    ent d y V := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  have oi := part_order Z ba (fun _ h => h) part
  apply reflect_order Z ba part enum onto cut.1 (cm.2 _ _ yy).2.1
  intro α ga gd
  obtain_dep ⟨Ω,gen,gb,e,Q,L,X',val,Γ,gg,eq⟩ := factor_filter Z stage enum onto part ga
  obtain_dep ⟨j,cj,all,ji⟩ := check_map_l oi zf ga gd
  obtain_dep ⟨_,_,_,_,v,_,_,read⟩ := realized_point Z hw py gen gb stage e enum onto
    part gg val ga eq gd j cj
  obtain ⟨gs,gn⟩ := (hit_meet Z ba part ga (cm.2 _ _ us).2.1 neg.1 cut).mp gd
  have no := mt (read.2 _ _ ax).mpr ((hit_neg Z ba part ga (cm.2 _ _ ax).2.1 neg).mp gn)
  have tree := (read.2 _ _ us).mp gs
  apply (read.2 _ _ yy).mpr
  intro k hk
  obtain_dep ⟨l,hl,rfl⟩ := (all _ _).mp hk
  by_contra miss
  apply no
  intro m hm
  obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp hm
  obtain_dep ⟨r,hr,ar,lr⟩ := join_nat Z hw ha hl
  obtain_dep ⟨t,ht,vt⟩ := tree _ ((image_member_l j ji all).mpr hr)
  obtain_dep ⟨i,hi,rfl⟩ := (all _ _).mp ht
  refine ⟨j i,(image_member_l j ji all).mpr (Classical.byContradiction fun out => miss
    ⟨j i,(image_member_l j ji all).mpr (cov _ hi out),trim ((image_subset_iff_l j ji all).mpr lr) vt⟩),
    trim ((image_subset_iff_l j ji all).mpr ar) vt⟩

variable (od : Cond_order_d M E T E) (hc : M.mem c E) (top : ∀ p, M.mem p E → ent p c T)
    (ba : Cba_d pairs D V z) (nt : NamedCharge_d M w E T c D V z t)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CanMeet_d / canMeet_m (E T c t D V X x) in M using I₀ :=
  ⟪∃ d, BooleanZF.meet_sat_d(D,V,X,x,d) ∧ ∃ p ∈ E, chargeAt_sat_l(E,T,c,t,d,p)⟫

include hw onto od hc top ba nt in
theoremₛ split_hit (hX : M.mem X D) (hs : M.mem s D) (hx : M.mem x D) (hy : M.mem y D)
    (rest : ∀ n d, Imp_d pairs D V x z n → Meet_d pairs D V s n d → ent d y V)
    (paid : CanMeet_d pairs E T c t D V X s) :
    CanMeet_d pairs E T c t D V X x ∨ CanMeet_d pairs E T c t D V X y := by
  obtain_dep ⟨d,m,p,hp,hit⟩ := paid
  obtain_dep ⟨Ω,gs,gp⟩ := internal_generic_l od enum onto hp (proper Z hp)
  have gb := gs.upward _ _ gp hc (top _ hp)
  obtain_dep ⟨e,ce,ef,ei⟩ := check_map_l od zf gs gb
  obtain_dep ⟨f,vf⟩ := name_value_l (R := T) (z := E) (U := Ω) nt.1
  have zz := preserves_zfc_l od Z gs
  have nat := image_omega_kp_l e ei ef zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have alg := (boolean_iff zz).mp (transfer_finite_boolean Z zz e ei ef ba)
  have ch := read_charge Z od gs hc top e ce nt vf
  obtain_dep ⟨U,st,du,good⟩ := witness_hit zz nat alg ch
    ((charge_hit_truth Z od gs hc e ce _ vf).mp ⟨p,gp,hit⟩)
  obtain ⟨xu,su⟩ := (st.2.2.1 _ ((image_member_l e ei ef).mpr hX) _
    ((image_member_l e ei ef).mpr hs) _ (Birth.checked_meet Z zz e ei ef m)).mp du
  have send a (ha : M.mem a D) (au : (extension_l M zf E T E Ω).mem (e a) U) :
      CanMeet_d pairs E T c t D V X a := by
    obtain_dep ⟨v,cut⟩ := ba.meet _ _ hX ha
    have vu := (st.2.2.1 _ ((image_member_l e ei ef).mpr hX) _ ((image_member_l e ei ef).mpr ha) _
      (Birth.checked_meet Z zz e ei ef cut)).mpr ⟨xu,au⟩
    obtain_dep ⟨q,gq,h⟩ := (charge_hit_truth Z od gs hc e ce v vf).mpr (good _ vu)
    exact ⟨v,cut,q,(gs.proper _ gq).1,h⟩
  by_cases yes : (extension_l M zf E T E Ω).mem (e x) U
  · exact .inl (send _ hx yes)
  obtain_dep ⟨n,neg⟩ := ba.imp _ _ hx ba.bot_mem
  obtain_dep ⟨l,cut⟩ := ba.meet _ _ hs neg.1
  have nu := (st.2.2.2 _ ((image_member_l e ei ef).mpr hx) _
    (Birth.checked_imp Z zz e ei ef ba hx neg)).mpr yes
  have lu := (st.2.2.1 _ ((image_member_l e ei ef).mpr hs) _ ((image_member_l e ei ef).mpr neg.1) _
    (Birth.checked_meet Z zz e ei ef cut)).mpr ⟨su,nu⟩
  exact .inr (send _ hy (st.2.1 _ lu _ ((image_member_l e ei ef).mpr hy)
    ((image_entry_iff_l e ei ef (KP.exists_pair kp) zz.1 _ _ _).mp (rest _ _ neg cut))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
