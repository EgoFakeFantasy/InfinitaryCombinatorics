import Formalizations.UniversalNull.StageSplice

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
variable {Z₂ Z₃ Z₄ Z₅ Z₆ Z₇ Z₈ Z₉ U₀ U₁ D₀ D₁ V₂ W₂ W₃ Λ₀ Ψ₀ Φ₀ Θ : M.Domain}
variable (stage : RandomStage_d pairs w P d O p X Y z A T t₀ N C K c f D V g U L Λ Φ)
    (hu : M.mem u D₀) (ue : ent u e S) (ut : ent u t S)
    (rel : ∀ x y, ent x y O ↔ M.mem x d ∧ M.mem y d ∧ ent x y R)
    (copy : M.IsSetBijectionFromTo pairs I s t) (serial : SerialCopy_d M s R I F)
    (big : BooleanZF.Boolean_d pairs A₁ V₁ o)
    (tag : TaggedTop_d pairs u R A₁ V₁ o Θ)
    (nz : ∀ l, M.mem l u → l ≠ B)
    (lift : BooleanZF.Cbh_d pairs D V z A₁ V₁ o G)
    (mono : ∀ x y t, ent x t G → ent y t G → x = y)

include hw py stage hu ue ut rel copy serial big tag nz lift mono in
theoremₛ splice_from_birth (hk : M.mem k w)
    (showD : ShowsBelow_d M R V₁ Θ Φ G)
    (base : BooleanZF.Cba_d pairs D₁ V₂ Z₀)
    (other : BooleanZF.Cbh_d pairs D₁ V₂ Z₀ A₁ V₁ o H)
    (support : SampleSupport_d pairs w P μ s R e J k D₁ V₂ Z₀ Φ₀ Ψ₀ Λ₀)
    (ff : fn Φ₀ e D₁) (fg : fn Ψ₀ s D₁)
    (showE : ShowsBelow_d M R V₁ Θ Φ₀ H)
    (showT : ShowsCopy_d M R V₁ Θ I Ψ₀ H)
    (agree : ∀ Y U Z, ent Y U Λ → ent U Z G → ∃ X, ent Y X Λ₀ ∧ ent X Z H) :
    SpliceAt pairs w P B R D₀ S F μ s t e J k d := by
  obtainₛ Φ',_ff,one := ⟪H ∘ Φ₀⟫ via ff, other.function
  obtainₛ Ψ',_fg,two := ⟪H ∘ Ψ₀⟫ via fg, other.function
  obtainₛ Q,powQ := ⟪𝒫(P)⟫
  obtainₛ M₀,un := ⟪Q ∪ A₁⟫
  obtainₛ Λ',_gr,three := ⟪Y,Z ∈ M₀ | ∃ X, entry_sat_l(Y,X,Λ₀) ∧ entry_sat_l(X,Z,H)⟫ using pairs
  have left : Carries_d M Φ₀ Φ' H := fun i y h => ((one i y).mp h).2
  have right : Carries_d M Ψ₀ Ψ' H := fun i y h => ((two i y).mp h).2
  have input : Carries_d M Λ₀ Λ' H := fun i y h => ((three i y).mp h).2.2
  refine stage_splice Z hw py stage hu ue ut rel copy serial big tag nz lift mono hk showD
    (move_support Z base big other support left right input) ?_ ?_ ?_
  · intro l U lu r hr lr
    obtain_dep ⟨X,hX,rx⟩ := ff.2.2 _ hr
    obtain_dep ⟨Z,_,xz⟩ := other.function.2.2 _ hX
    exact ⟨Z,(one _ _).mpr ⟨hr,X,rx,xz⟩,(showE _ _ _ rx xz _ _ lu).mp lr⟩
  · intro l U lu q r qr lr
    have hq := copy.1.1.input_mem_of_pairMember qr
    obtain_dep ⟨X,hX,qx⟩ := fg.2.2 _ hq
    obtain_dep ⟨Z,_,xz⟩ := other.function.2.2 _ hX
    exact ⟨Z,(two _ _).mpr ⟨hq,X,qx,xz⟩,(showT _ _ qr _ _ qx xz _ _ lu).mp lr⟩
  intro Y U Z yu uz
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ev,_⟩ := stage
  exact (three _ _).mpr ⟨(un _).mpr (.inl ((powQ _).mpr (((ev.2 _ _).mp yu).1.1))),
    (un _).mpr (.inr (lift.function.output_mem_of_pairMember uz)),agree _ _ _ yu uz⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
