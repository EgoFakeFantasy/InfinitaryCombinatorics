import Formalizations.UniversalNull.TaggedTop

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (alg : BooleanZF.Cba_d pairs D V z) (big : BooleanZF.Boolean_d pairs A S o)
    (hom : BooleanZF.Cbh_d pairs D V z A S o F)
    (mono : ∀ x y t, ent x t F → ent y t F → x = y)
    (reg : Reg_map_d M C K C D V z H) (fh : fn H C D)
variable (tag : TaggedTop_d pairs u R A S o Λ)
    (fw : fn W C u)
    (rule : ∀ p l, ent p l W ↔ ∃ X Y, ent p X H ∧ ent X Y F ∧ ent l Y Λ)
    (nz : ∀ a, M.mem a u → a ≠ B)

include alg big hom reg tag fw rule nz in
theoremₛ labelled_regular : Reg_map_d M C K C u R B W := by
  refine ⟨fun p hp _ => (fw.2.2 p hp).imp fun _ h => h.2,
    fun p l pl => ⟨fw.input_mem_of_pairMember pl,proper Z (fw.input_mem_of_pairMember pl),
      fw.output_mem_of_pairMember pl,nz _ (fw.output_mem_of_pairMember pl)⟩,?_,?_,?_⟩
  · intro p q l r pl qr pq
    obtain_dep ⟨X,Y,px,xy,ly⟩ := (rule p l).mp pl
    obtain_dep ⟨U,E,qu,ue,re⟩ := (rule q r).mp qr
    exact (tag.2.2.2 _ _ _ _ ly re).mpr (hom.toBh_d.mono_l pairs alg.toBoolean_d big xy ue
      (reg.mono _ _ _ _ px qu pq))
  · intro p q l r pl qr cmp
    obtain_dep ⟨X,Y,px,xy,ly⟩ := (rule p l).mp pl
    obtain_dep ⟨U,E,qu,ue,re⟩ := (rule q r).mp qr
    obtain_dep ⟨y,⟨hy,ne,yy⟩,ye⟩ := (tag_map Z tag nz ly re).mp cmp
    obtain_dep ⟨x,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom alg big hy
    exact reg.compat _ _ _ _ px qu ⟨x,⟨adj.2.1,adj.positive_l pairs alg.toBoolean_d big hom.zero ne,
      (adj.2.2 _ _ xy).mp yy⟩,(adj.2.2 _ _ ue).mp ye⟩
  intro l hl _ p r pr lr
  obtain_dep ⟨X,Y,px,xy,ry⟩ := (rule p r).mp pr
  obtain_dep ⟨y,hy,ly⟩ := tag.1.1.2.2 _ hl
  obtain_dep ⟨x,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom alg big hy
  have ne := adj.positive_l pairs alg.toBoolean_d big hom.zero (tag.2.1 _ _ ly)
  obtain_dep ⟨s,hs,ns,red⟩ := reg.reduction _ adj.2.1 ne _ _ px
    ((adj.2.2 _ _ xy).mp ((tag.2.2.2 _ _ _ _ ly ry).mp lr))
  refine ⟨s,hs,ns,?_⟩
  intro q b qb qs
  obtain_dep ⟨U,E,qu,ue,be⟩ := (rule q b).mp qb
  exact (tag_map Z tag nz ly be).mpr
    ((badj_cmp_l zf alg.toBoolean_d big hom.toBh_d adj ue).mpr (red _ _ qu qs))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
