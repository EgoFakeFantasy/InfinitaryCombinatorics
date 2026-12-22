import Formalizations.UniversalNull.ColumnMap
import Formalizations.UniversalNull.FibreReading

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
open Forest Insertion
open Support
variable {z₀ z₁ Φ Ψ Λ : M.Domain}
variable (base : BooleanZF.Cba_d pairs K L z₀) (part : PositivePart_d M K L z₀ B R)
    (src : Regular_d M B R A T z) (pr : Projection_d pairs C S B R f)
    (reg : Regular_d M C S D V z)
variable (col : ColumnMap_d pairs K L z₀ D V z f j)
    (proj : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)

include part col proj in
theoremₛ column_labels :
    ∃ W J Φ, TopReading_d pairs B R C D V z W J Φ ∧ M.IsSetInjective pairs Φ ∧
      (∀ p, M.mem p B → ∀ X, ent p X j ↔ ent p X Φ) ∧
      ∀ x y, ent x y J → M.mem x W ∧ M.mem y W := by
  obtain_dep ⟨A,σ,sub,bj,more⟩ := extend_labels Z col.1
  have bot := more _ _ col.2.1
  obtainₛ W,pos := ⟪p ∈ A | ¬ p = z₀⟫
  have bw : M.MemberSubset B W := by
    intro p hp
    obtain ⟨hk,ne⟩ := (part.1 p).mp hp
    exact (pos _).mpr ⟨sub _ hk,ne⟩
  obtainₛ Φ,ff,read := ⟪p ∈ W ↦ X ∈ D | entry_sat_l(p,X,σ)⟫ using pairs
  case total => exact fun p hp => (bj.1.1.2.1 p).mp ((pos _).mp hp).1
  case unique => exact fun p _ => bj.1.1.1.2 p
  case bound => exact fun _ _ _ px => bj.1.1.output_mem_of_pairMember px
  have old p (hp : M.mem p B) X : ent p X j ↔ ent p X Φ := by
    refine ⟨fun px => (read _ _).mpr ⟨bw _ hp,more _ _ px⟩,fun px => ?_⟩
    obtain_dep ⟨Y,_,py⟩ := col.1.1.2.2 p ((part.1 _).mp hp).1
    exact (bj.1.1.1.2 p Y X (more _ _ py) ((read _ _).mp px).2) ▸ py
  obtainₛ J,graph,rel := ⟪p,q ∈ W | ∃ X Y,
    entry_sat_l(p,X,Φ) ∧ entry_sat_l(q,Y,Φ) ∧ entry_sat_l(X,Y,V)⟫ using pairs
  have order p q X Y (px : ent p X Φ) (qy : ent q Y Φ) : ent p q J ↔ ent X Y V := by
    refine ⟨fun pq => ?_,fun le => (rel _ _).mpr ⟨ff.input_mem_of_pairMember px,
      ff.input_mem_of_pairMember qy,X,Y,px,qy,le⟩⟩
    obtain_dep ⟨_,_,U,T,pu,qt,ut⟩ := (rel _ _).mp pq
    exact (ff.1.2 p U X pu px) ▸ (ff.1.2 q T Y qt qy) ▸ ut
  refine ⟨W,J,Φ,⟨bw,ff,?_,?_,order,?_,?_⟩,?_,old,fun x y xy =>
    ⟨((rel _ _).mp xy).1,((rel _ _).mp xy).2.1⟩⟩
  · rintro p X px rfl
    obtain ⟨hp,px'⟩ := (read _ _).mp px
    exact ((pos _).mp hp).2 (bj.1.2 _ _ _ px' bot)
  · intro X hx nx
    obtain_dep ⟨p,hp,px⟩ := bj.2 X hx
    have ne : p ≠ z₀ := fun e => nx (bj.1.1.1.2 _ _ _ px (e.symm ▸ bot))
    exact ⟨p,(read _ _).mpr ⟨(pos _).mpr ⟨hp,ne⟩,px⟩⟩
  · intro p hp q hq
    obtain_dep ⟨X,_,px⟩ := ff.2.2 p (bw _ hp)
    obtain_dep ⟨Y,_,qy⟩ := ff.2.2 q (bw _ hq)
    rw [part.2 _ _,and_iff_right hp,and_iff_right hq,order p q X Y px qy]
    exact col.2.2.1 p q X Y ((old _ hp _).mpr px) ((old _ hq _).mpr qy)
  · intro p hp X px x hx q _ qp key
    exact (col.2.2.2 _ _ ((old _ hp _).mpr px) _ _ ((proj _ _).mpr ⟨hx,key⟩)).mpr
      (((part.2 _ _).mp qp).2.2)
  exact fun p q X px qx => bj.1.2 _ _ _ ((read _ _).mp px).2 ((read _ _).mp qx).2

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
