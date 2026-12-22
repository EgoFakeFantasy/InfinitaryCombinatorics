import Formalizations.UniversalNull.PrefixTests
import Formalizations.UniversalNull.Fixed

/-! Extract a single eligible move and a positive common strengthening from an arbitrary prescribed tail. -/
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

open Forest Prefix Compression Insertion
variable {ψ γ D₂ H₂ : M.Domain}

include Z in
theoremₛ test_at_level (spec : Tests_d pairs w P D₂ L O o e I a F ψ H₂ G D T)
    (hn : M.mem n w) :
    ∃ R, M.mem R T ∧ ∀ g y, ent g y R ↔ M.mem g G ∧ M.mem y D ∧
      Eligible_d pairs w P D₂ L O o e I a F ψ H₂ n g y := by
  obtainₛ Q,un := ⟪G ∪ D⟫
  obtainₛ R,rel,graph := ⟪g,y ∈ Q | g ∈ G ∧ y ∈ D ∧
    eligible_sat_l(w,P,D₂,L,O,o,e,I,a,F,ψ,H₂,n,g,y)⟫ using pairs
  have law g y := (graph g y).trans
    ⟨fun p => p.2.2,fun p => ⟨(un g).mpr (.inl p.1),(un y).mpr (.inr p.2.1),p⟩⟩
  exact ⟨R,(spec R).mpr ⟨rel.1,n,hn,law⟩,law⟩

theoremₛ run_choice (alg : BooleanZF.Cba_d pairs D V z) (pos : PositivePart_d M D V z B S)
    (run : Runs_d M D V G T q d) (hd : M.mem d D) (hr : M.mem r B)
    (rd : ent r d V) (test : M.mem R T) :
    ∃ g x y u, M.mem g G ∧ M.mem x D ∧ M.mem y D ∧ ent q x g ∧ ent g y R ∧
      M.mem u B ∧ ent u r V ∧ ent u x V ∧ ent u y V := by
  obtain ⟨ha,nr⟩ := (pos.1 _).mp hr
  obtain_dep ⟨v,neg⟩ := alg.imp r z ha alg.bot_mem
  apply Classical.byContradiction
  intro no
  apply nr
  apply alg.toBoolean_d.disjoint_l pairs ha ha neg (alg.order.refl r ha)
  refine alg.order.trans _ _ _ ha hd neg.1 rd (run R test v neg.1 ?_)
  intro g hg x hx y hy qx gy l hl lx ly
  apply (neg.2 l hl).mpr
  intro u m
  obtain ⟨ul,ur⟩ := BooleanZF.meet_bounds_d pairs alg.order m
  have eq : u = z := by
    apply Classical.byContradiction
    intro ne
    exact no ⟨g,x,y,u,hg,hx,hy,qx,gy,(pos.1 _).mpr ⟨m.1,ne⟩,ur,
      alg.order.trans _ _ _ m.1 hl hx ul lx,alg.order.trans _ _ _ m.1 hl hy ul ly⟩
  exact eq ▸ alg.order.refl _ m.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
