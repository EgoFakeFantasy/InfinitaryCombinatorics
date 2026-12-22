import Formalizations.UniversalNull.BoxHit

/-! Take the orbit join inside the same early complete range. For a rectangle the second factor is fixed pointwise, so the orbit join is still a rectangle. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable {F₀ U' G₃ G₄ Γ₃ Γ₄ Ξ Ξ' : M.Domain}
    (cart : prod X w P) (fam : Family_d pairs w P X F₀) (grp : AutGroup_d M X U' F₀)
    (alg : Cba_d pairs Y L z) (pp : PositivePart_d M Y L z B R)
    (rep : LabelAction_d pairs F₀ Y L G₃ Γ)
    (small : fin Ω) (idx : TapeIndex_d M w Ω Ω₀)
variable {W' : M.Domain} (subΩ : M.MemberSubset Ω w) (ne : ∃ i, M.mem i Ω)
    (keys : KeyTapes_d M w Ω Ω₀) (box : KeyCylinder_d M w P Ω Ω₀ U)
    (up : LabelAction_d pairs F₀ D V G₁ Γ₁)
    (moves : TensorMoves_d pairs w P Ω Ω₀ B Φ Ψ Γ Γ₁)
    (test : DenseBases_d pairs w P F₀ z B R Γ Ξ ∨ ProductBases_d pairs w P F₀ z B R Γ Δ W' Θ)

include up in
theoremₛ label_invariant_iff (action : Action_d pairs D V G₁ Q) (hx : M.mem x D) :
    M.mem x Q ↔ LabelInvariant_d M Γ₁ x := by
  rw [action.2.2.2.2, and_iff_right hx]
  constructor
  · exact fun h _ _ sb => h _ (up.1.output_mem_of_pairMember sb)
  intro inv β hb
  obtain_dep ⟨σ,sb⟩ := (up.2.1 _).mp hb
  exact inv _ _ sb

include stage rep up moves in
theoremₛ tensor_orbit (early : EarlierBase_d pairs w P F₀ z B R Γ Δ)
    (mem : InLift_d pairs D V z Φ Ψ Δ x)
    (orbit : ∀ r, M.mem r N ↔ Moves_d pairs G₁ x r) (sup : Bsup_d pairs D V N y) :
    InLift_d pairs D V z Φ Ψ Δ y := by
  obtain_dep ⟨Y',L',B',R',b',G',Γ',π',base,ps,eq⟩ := early
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,cm,cols,_⟩ := stage
  intro A' closed columns tests
  refine closed.2.1 _ ?_ _ sup
  intro r hr
  obtain_dep ⟨β,hb,xr⟩ := (orbit _).mp hr
  obtain_dep ⟨σ,sb⟩ := (up.2.1 _).mp hb
  have hs := up.1.input_mem_of_pairMember sb
  obtain_dep ⟨γ,_,sg⟩ := rep.1.2.2 _ hs
  obtain_dep ⟨γ',_,sg'⟩ := base.2.2.1.1.2.2 _ hs
  obtain_dep ⟨τ,α,_,_,move⟩ := moves _ _ _ sg sb
  have hom := complete_motion Z alg (label_aut Z up sb)
  obtain_dep ⟨H',old,read⟩ := complete_preimage Z hom closed
  apply (read _ _ xr).mp
  refine mem H' old ?_ ?_
  · intro p a u pa au
    obtain_dep ⟨q,hq,pq⟩ := positive_label Z base sg' (ps.2.1.input_mem_of_pairMember pa)
    obtain_dep ⟨b,hb,qb⟩ := ps.2.1.2.2 _ hq
    obtain_dep ⟨v,_,bv⟩ := cols.2.2 _ hb
    have ab := eq _ _ _ sg' sg _ _ _ _ pq pa qb
    exact (read _ _ (move.2.1 _ _ _ _ ab au bv)).mpr (columns _ _ _ qb bv)
  intro U i ui
  obtain_dep ⟨v,twin⟩ := move.2.2.1
  obtain_dep ⟨W',back⟩ := pre_exists Z P v U
  have cu := (cm.2 _ _ ui).1
  have pre := twin_pre Z (swap_twin Z twin) cu.1 back
  obtain_dep ⟨j,_,wj⟩ := cm.1 _ (pre_clopen Z twin.2.1 twin.2.2.2.2 cu back)
  exact (read _ _ (move.2.2.2 _ _ _ _ pre ui wj)).mpr (tests _ _ wj)


variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate FixedRectangle_d / fixedRectangle_m (D V z I Φ Ψ Δ Θ Γ₁ p) in M using Λ :=
  ⟪∃ x i s v d, x ∈ I ∧ inLift_sat_l(D,V,z,Φ,Ψ,Δ,x) ∧ labelInvariant_sat_l(Γ₁,x) ∧
    entry_sat_l(i,s,Θ) ∧ entry_sat_l(s,v,Φ) ∧ v ∈ I ∧ labelInvariant_sat_l(Γ₁,v) ∧
    BooleanZF.meet_sat_d(D,V,x,v,d) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) ∧
    entry_sat_l(d,p,V)⟫

include hw py onto stage part cart fam grp alg pp rep small subΩ ne keys up moves test in
theoremₛ tensor_fixed (hp : M.mem p I) (fixed : LabelInvariant_d M Γ₁ p) :
    (DenseBases_d pairs w P F₀ z B R Γ Ξ →
      ∃ θ, M.mem θ Ξ ∧ ∃ x, M.mem x I ∧ ent x p V ∧
        InLift_d pairs D V z Φ Ψ θ x ∧ LabelInvariant_d M Γ₁ x) ∧
    (ProductBases_d pairs w P F₀ z B R Γ Δ W' Θ →
      FixedRectangle_d pairs D V z I Φ Ψ Δ Θ Γ₁ p) := by
  obtain ⟨early,rect⟩ := unmasked_local Z hw py enum onto stage part cart fam grp alg pp rep small
    subΩ ne keys up moves test hp fixed
  obtain_dep ⟨Q,action⟩ := label_fixed Z grp up
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  have live {x y} (hx : M.mem x D) (nz : x ≠ z) (hy : M.mem y D) (xy : ent x y V) : y ≠ z :=
    fun eq => nz (ba.order.antisymm _ _ hx ba.bot_mem (eq ▸ xy) (ba.bot_le _ hx))
  have pq := (label_invariant_iff Z up action ((part.1 _).mp hp).1).mpr fixed
  constructor
  · intro den
    obtain_dep ⟨θ,hθ,x,hx,xp,mem⟩ := early den
    obtain ⟨xd,nz⟩ := (part.1 _).mp hx
    obtain_dep ⟨y,hy,⟨N,read,sup⟩,least⟩ := orbit_projection Z ba action xd
    have xy := (least y hy).mp (ba.order.refl _ sup.1)
    exact ⟨θ,hθ,y,(part.1 _).mpr ⟨sup.1,live xd nz sup.1 xy⟩,(least _ pq).mpr xp,
      tensor_orbit Z stage rep up moves (den.2.1 _ hθ) mem read sup,
      (label_invariant_iff Z up action sup.1).mp hy⟩
  intro legs
  obtain_dep ⟨x,i,a,v,d,hx,mem,ia,av,hv,meet,nz,dp⟩ := rect legs
  have fv : LabelInvariant_d M Γ₁ v := by
    intro σ β sb
    obtain_dep ⟨γ,_,sg⟩ := rep.1.2.2 _ (up.1.input_mem_of_pairMember sb)
    obtain_dep ⟨_,_,_,_,move⟩ := moves _ _ _ sg sb
    exact move.2.1 _ _ _ _ (legs.2.1.2 _ _ ia _ _ sg) av av
  have vq := (label_invariant_iff Z up action ((part.1 _).mp hv).1).mpr fv
  obtain_dep ⟨y,t,hy,_,cut,⟨N,read,sup⟩,dt,least⟩ :=
    orbit_meet Z ba action ((part.1 _).mp hx).1 vq meet
  have nt := live meet.1 nz cut.1 dt
  have ny := live cut.1 nt sup.1 (meet_bounds_d pairs ba.order cut).1
  exact ⟨y,i,a,v,t,(part.1 _).mpr ⟨sup.1,ny⟩,
    tensor_orbit Z stage rep up moves legs.1 mem read sup,
    (label_invariant_iff Z up action sup.1).mp hy,ia,av,hv,fv,cut,nt,least _ pq dp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
