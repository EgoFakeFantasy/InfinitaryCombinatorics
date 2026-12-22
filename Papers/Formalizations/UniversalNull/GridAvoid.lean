import Formalizations.UniversalNull.GridCopies

/-! A single positive refinement avoids every payload copy from an arbitrary finite prefix-test grid. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate GridAvoid_d / gridAvoid_m () bound in M using Λ :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
     B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Δ,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I,J) → booleanStage_sat_l(B₀,R₀) →
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,z,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,D₀,V₀,F₀,G₀,k₀,Ψ₀,Φ₀) →
    positivePart_sat_l(D₀,V₀,z,I₀,J₀) → projectSection_sat_l(B,R,B₀,R₀,π,Δ) →
    ∃ g q Δ₄, inputPath_sat_l(D₀,V₀,z,Φ₀,Ψ₀,D,V,z,Φ,Ψ,Δ,g) ∧
      projectSection_sat_l(I,J,I₀,J₀,q,Δ₄) ∧
      (∀ i j, entry_sat_l(i,j,Δ₄) ↔ i ∈ I₀ ∧ entry_sat_l(i,j,g)) ∧
      ∀ L O o e p u x s v d, Prefix.bits_sat_l(w,L,O,o,e) → finite_sat_l(w,L) →
        p ∈ I → ¬ hasRectangle_sat_l(I,J,Δ₄,Φ,p) → entry_sat_l(u,x,g) → entry_sat_l(s,v,Φ) →
        BooleanZF.meet_sat_d(D,V,x,v,d) → ¬ Formula.satisfies_extensionalEq_iff_eq(d,z) →
        ∃ Y N, gridCopies_sat_l(w,P,L,O,e,D,V,z,Φ,Ψ,p,Y,N) ∧ finite_sat_l(w,N) ∧
      ∃ r ∈ I, entry_sat_l(r,d,V) ∧ ∀ i ∈ N, ∀ j ∈ I, entry_sat_l(j,r,V) → ¬ entry_sat_l(j,i,V)⟫

include hw py onto bs stage part bs₀ old pos path leg res grid in
theoremₛ grid_residual (small : fin L) (hp : M.mem p I) (no : ¬ HasRectangle_d M I J Δ₄ Φ p)
    (ux : ent u x g) (sv : ent s v Φ) (meet : Meet_d pairs D V x v d) (nz : d ≠ z) :
    ∃ Y N, GridCopies_d pairs w P L O e D V z Φ Ψ p Y N ∧ fin N ∧
      ∃ r, M.mem r I ∧ ent r d V ∧ ∀ i, M.mem i N → ∀ j, M.mem j I → ent j r V → ¬ ent j i V := by
  obtain_dep ⟨Y,N,copies,sub,finite,sep⟩ :=
    grid_copies Z hw py enum onto bs stage grid small ((part.1 p).mp hp).1
  obtain_dep ⟨y,hy,r,m,nr,yv,avoid,_⟩ :=
    one_track_avoid Z hw py enum onto bs stage part bs₀ old pos path leg res hp no ux sv meet nz sub finite sep
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,_,ff,_⟩ := stage
  obtain ⟨rx,ry⟩ := meet_bounds_d pairs ba.order m
  have rv := ba.order.trans _ _ _ m.1 hy (ff.output_mem_of_pairMember sv) ry yv
  refine ⟨Y,N,copies,finite,r,(part.1 r).mpr ⟨m.1,nr⟩,(meet.2 _ m.1).mpr ⟨rx,rv⟩,?_⟩
  intro i hi j hj jr ji
  obtain ⟨hd,ne⟩ := (part.1 j).mp hj
  have jy := ba.order.trans _ _ _ hd m.1 hy jr ry
  exact ne (ba.order.antisymm _ _ hd ba.bot_mem (((avoid _ hi).2 _ hd).mpr ⟨jy,ji⟩)
    (ba.bot_le _ hd))

theoremₛ grid_avoid (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    GridAvoid_d pairs := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J
     B₀ R₀ b₀ K₃ H₀ A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀ I₀ J₀ π Δ
    hw py bs stage part bs₀ old pos ps
  obtain_dep ⟨g,q,Δ₄,sq⟩ := stable_random Z hw py enum onto ps.1 old stage pos.1 part.1
  have path := input_path_of_square Z old stage ps.2 sq
  obtain_dep ⟨_,_,_,_,_,_,_,_,pr,sec,im,_⟩ := sq
  have leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄ :=
    ⟨part_projection Z pos part pr, part_section Z pos part pr sec⟩
  refine ⟨g,q,Δ₄,path,leg,im,?_⟩
  intro L O o e p u x s v d grid small hp no ux sv meet nz
  exact grid_residual Z hw py enum onto bs stage part bs₀ old pos path leg
    (fun _ _ t => ((im _ _).mp t).2) grid small hp no ux sv meet nz

def gridAvoid : Sentence := ⟨gridAvoid_m,gridAvoid_m_freeClosed⟩

theoremₛ derives_gridAvoid : Derives ZFC gridAvoid := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (gridAvoid_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (grid_avoid z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
