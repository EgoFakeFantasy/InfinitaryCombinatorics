import Formalizations.UniversalNull.CohenVertex
import Formalizations.UniversalNull.FaUnit
import Formalizations.UniversalNull.FastArrival

/-! The completion of a singleton forcing has exactly one positive serial and embeds completely in any nontrivial top. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
open Forest RandomInput Insertion Samples
variable (single : ∀ x, M.mem x D ↔ x = u)
    (diag : ∀ x y, ent x y v ↔ M.mem x D ∧ y = x)
    (od : Cond_order_d M D v D)
    (reg : Regular_d M D v A T z)
    (alg : BooleanZF.Cba_d pairs A T z)
    (base : BooleanZF.Cba_d pairs B R o)

include single diag od reg alg base in
theoremₛ one_top_lift (hb : M.mem b B) (nb : b ≠ o) :
    ∃ F, BooleanZF.Cbh_d pairs A T z B R o F ∧
      (∀ x y p, ent x p F → ent y p F → x = y) := by
  obtain_dep ⟨P,S,part⟩ := positive_part Z B R o
  have op := part_order Z base (fun _ h => h) part
  have bp := (part.1 _).mpr ⟨hb,nb⟩
  obtain_dep ⟨f,pr,_⟩ := to_one Z op bp single ((diag _ _).mpr ⟨(single u).mpr rfl,rfl⟩)
  obtain_dep ⟨K,L,n,fam,empty,ord,big⟩ := ropen_completion_l zf op
  have eq := Z.1.eq_of_same_members n z fun x =>
    ⟨fun h => (empty x h).elim,fun h => (reg.2.1 x h).elim⟩
  subst n
  have ro : Regular_d M P S K L z := ⟨fam,empty,ord⟩
  obtain_dep ⟨Φ,hom,_,inj⟩ := complete_pull Z pr op od reg ro alg big
  obtain_dep ⟨g,iso,_,read⟩ := identify_part Z base part ro
  obtainₛ Ψ,inv,back := ⟪invₛ(g)⟫ via iso
  have last := big.order_iso_l pairs base.toBoolean_d inv
    (fun _ _ _ _ px qy => read _ _ _ _ ((back _ _).mp px) ((back _ _).mp qy))
  obtain_dep ⟨F,ff,comp⟩ := compose_graph Z hom last
  exact ⟨F,compose_complete Z hom last comp ff,fun _ _ _ => compose_mono comp inj inv.1.2⟩

include single diag reg alg in
theoremₛ one_top_serial : ∃ f, TaggedTop_d pairs D v A T z f ∧ ent u D f := by
  have hd := (reg.1 _).mpr (full_open Z D v)
  have du := (single u).mpr rfl
  have nz : D ≠ z := fun eq => reg.2.1 u (eq ▸ du)
  obtainₛ f,ff,read := ⟪x ∈ D ↦ y ∈ A | y = D⟫ using pairs
  have constant x (hx : M.mem x D) := (read x D).mpr ⟨hx,rfl⟩
  refine ⟨f,⟨⟨ff,?_⟩,?_,?_,?_⟩,constant u du⟩
  · intro x y p xp yp
    exact ((single _).mp (ff.input_mem_of_pairMember xp)).trans
      ((single _).mp (ff.input_mem_of_pairMember yp)).symm
  · intro x y xy
    exact fun eq => nz (((read _ _).mp xy).2.symm.trans eq)
  · intro x hx ne
    obtain_dep ⟨p,hp⟩ := nonempty_open Z reg ne
    have sub t (ht : M.mem t x) := (((reg.1 _).mp hx).1 _ ht).1
    have eq := Z.1.eq_of_same_members D x fun y =>
      ⟨fun h => (((single _).mp (sub p hp)).trans ((single _).mp h).symm) ▸ hp,sub y⟩
    exact ⟨u,eq ▸ constant _ du⟩
  intro x y a b xa yb
  obtain ⟨hx,rfl⟩ := (read _ _).mp xa
  obtain ⟨hy,rfl⟩ := (read _ _).mp yb
  exact iff_of_true ((diag _ _).mpr ⟨hx,((single _).mp hy).trans ((single _).mp hx).symm⟩)
    (alg.order.refl _ hd)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
