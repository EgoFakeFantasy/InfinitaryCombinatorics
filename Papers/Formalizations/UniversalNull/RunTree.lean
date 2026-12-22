import Formalizations.UniversalNull.RunUnion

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
open YesMetaZFC.SetTheory.Combinatorics
variable {θ θ₀ θ₁ Δ : M.Domain}
variable (reg : M.IsRegularCardinal pairs k) (ak : M.mem a k)

include reg in
theoremₛ empty_run (X L : M.Domain) : ∃ s, (∀ p, ¬ M.mem p s) ∧ LegalRun_d pairs k X L s := by
  obtainₛ s,hs := ⟪∅[M]⟫
  have none i x (ix : ent i x s) : False := by
    obtain_dep ⟨p,_,hp⟩ := ix
    exact hs _ hp
  have sk := reg.1.1.empty_mem_of_nonempty kp reg.isLimitOrdinal.2.1 hs
  refine ⟨s,hs,⟨s,sk,⟨⟨fun _ h => (hs _ h).elim,fun i x _ ix _ => (none _ _ ix).elim⟩,
    fun i => ⟨fun h => (hs _ h).elim,?_⟩,fun _ h => (hs _ h).elim⟩⟩,
    fun _ _ ix => (none _ _ ix).elim⟩
  rintro ⟨x,ix⟩
  exact (none _ _ ix).elim

include reg in
theoremₛ run_tree (L : M.Domain) (pr : fn R X I) :
    ∃ T V F, Cond_order_d M T V T ∧ fn F T I ∧
      (∀ s, M.mem s T ↔ LegalRun_d pairs k X L s ∧ ∃ x, LastMove_d M s x) ∧
      (∀ t s, ent t s V ↔ M.mem t T ∧ M.mem s T ∧ M.MemberSubset s t) ∧
      ∀ s i, ent s i F ↔ M.mem s T ∧ ∃ x, LastMove_d M s x ∧ ent x i R := by
  obtain_dep ⟨B,tree⟩ := tr_space_l pairs zf reg.1.1 X
  obtainₛ T,hT := ⟪s ∈ B | legalRun_sat_l(k,X,L,s) ∧ ∃ x, lastMove_sat_l(s,x)⟫ using pairs
  have read s : M.mem s T ↔ LegalRun_d pairs k X L s ∧ ∃ x, LastMove_d M s x :=
    (hT s).trans ⟨And.right,fun h => ⟨(tree s).mpr h.1.1,h⟩⟩
  obtainₛ V,_gr,rel := ⟪t,s ∈ T | s ⊆ t⟫ using pairs
  have ord : Cond_order_d M T V T := by
    refine ⟨fun s hs => (rel _ _).mpr ⟨hs,hs,fun _ h => h⟩,?_,
      fun _ _ bad => (KP.mem_irrefl_d kp T ((rel _ _).mp bad).2.1).elim⟩
    intro s t u hs ht hu st tu
    exact (rel _ _).mpr ⟨hs,hu,fun p h => ((rel _ _).mp st).2.2 _ (((rel _ _).mp tu).2.2 _ h)⟩
  obtainₛ F,ff,law := ⟪s ∈ T ↦ i ∈ I | ∃ x, lastMove_sat_l(s,x) ∧ entry_sat_l(x,i,R)⟫ using pairs
  case total =>
    intro s hs
    obtain_dep ⟨⟨⟨θ,hθ,fs⟩,_⟩,x,ex⟩ := (read _).mp hs
    obtain_dep ⟨j,jx,nxt⟩ := ex
    obtain_dep ⟨i,_,xi⟩ := pr.2.2 x (fs.output_mem_of_pairMember jx)
    exact ⟨i,x,⟨j,jx,nxt⟩,xi⟩
  case unique =>
    rintro s hs i j ⟨x,ex,xi⟩ ⟨y,ey,yj⟩
    obtain rfl := last_move_unique Z reg ((read s).mp hs).1.1 ex ey
    exact pr.1.2 _ _ _ xi yj
  case bound =>
    rintro s i _ ⟨x,_,xi⟩
    exact pr.output_mem_of_pairMember xi
  exact ⟨T,V,F,ord,ff,read,rel,law⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
